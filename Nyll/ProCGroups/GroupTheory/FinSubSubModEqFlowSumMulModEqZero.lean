/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Int.ModEq
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.Quot
import Mathlib.Tactic.Abel

/-! # Integer flows and vertex potentials

An edge weight that vanishes modulo `q` on every integral flow is a difference of vertex
potentials modulo `q`. Integer chains with prescribed boundaries give the potentials after
choosing one representative in each component.
-/

@[expose] public section

namespace AlgebraicCurves.Foundations.Algebra.Proofs
namespace Fin_exists_forall_sub_sub_modEq_of_forall_flow_sum_mul_modEq_zero
namespace PhiFin

variable {V : Type*} [DecidableEq V] {E : Type*} [Fintype E]

/-- Conservation of the integer edge weights at every vertex. -/
def IsFlow (src tgt : E → V) (ε : E → ℤ) : Prop :=
  ∀ i : V, (∑ e, if src e = i then ε e else 0) = (∑ e, if tgt e = i then ε e else 0)

/-- The boundary sends an edge to its target vertex minus its source vertex. -/
def boundary (src tgt : E → V) : (E → ℤ) →ₗ[ℤ] (V → ℤ) :=
  Fintype.linearCombination ℤ (fun e ↦ Pi.single (tgt e) 1 - Pi.single (src e) 1)

theorem boundary_apply (src tgt : E → V) (ε : E → ℤ) (i : V) :
    boundary src tgt ε i = (∑ e, if tgt e = i then ε e else 0) -
      (∑ e, if src e = i then ε e else 0) := by
  rw [boundary, Fintype.linearCombination_apply, Finset.sum_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.single_apply, smul_eq_mul, mul_sub, mul_ite,
    mul_one, mul_zero, eq_comm]

theorem isFlow_iff_boundary_eq_zero (src tgt : E → V) (ε : E → ℤ) :
    IsFlow src tgt ε ↔ boundary src tgt ε = 0 := by
  rw [funext_iff]
  simp only [boundary_apply, Pi.zero_apply, sub_eq_zero]
  exact forall_congr' (fun _ ↦ eq_comm)

private theorem boundary_single [DecidableEq E] (src tgt : E → V) (e : E) :
    boundary src tgt (Pi.single e 1) = Pi.single (tgt e) 1 - Pi.single (src e) 1 := by
  rw [boundary, Fintype.linearCombination_apply_single, one_smul]

theorem sum_mul_coboundary_eq_zero [Finite V]
    (src tgt : E → V) (ψ : V → ℤ) (ε : E → ℤ)
    (hε : IsFlow src tgt ε) : ∑ e, ε e * (ψ (tgt e) - ψ (src e)) = 0 := by
  let : Fintype V := Fintype.ofFinite V
  let evaluate : (V → ℤ) →ₗ[ℤ] ℤ := Fintype.linearCombination ℤ ψ
  have hs (v : V) : evaluate (Pi.single v 1) = ψ v := by
    dsimp only [evaluate]
    rw [Fintype.linearCombination_apply_single, one_smul]
  have hboundary : boundary src tgt ε =
      ∑ e, ε e • (Pi.single (tgt e) 1 - Pi.single (src e) 1) := rfl
  have hsum : evaluate (boundary src tgt ε) = ∑ e, ε e * (ψ (tgt e) - ψ (src e)) := by
    rw [hboundary, map_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [map_smul, map_sub, hs (tgt e), hs (src e), smul_eq_mul]
  rw [← hsum, (isFlow_iff_boundary_eq_zero src tgt ε).mp hε, map_zero]

/-- Two vertices are related if they occur as the boundary of an integral edge chain. -/
private def boundarySetoid (src tgt : E → V) : Setoid V where
  r u v := ∃ ε : E → ℤ, boundary src tgt ε = Pi.single v 1 - Pi.single u 1
  iseqv := by
    constructor
    · intro u
      exact ⟨0, by rw [map_zero, sub_self]⟩
    · rintro u v ⟨ε, hε⟩
      exact ⟨-ε, by rw [map_neg, hε, neg_sub]⟩
    · rintro u v w ⟨ε, hε⟩ ⟨η, hη⟩
      refine ⟨ε + η, ?_⟩
      rw [map_add, hε, hη]
      abel

/-- Weights that vanish on all flows are differences of vertex potentials modulo `q`. -/
private theorem exists_potential (src tgt : E → V) (q : ℤ) (τ : E → ℤ)
    (hτ : ∀ ε : E → ℤ, IsFlow src tgt ε → (∑ e, ε e * τ e) ≡ 0 [ZMOD q]) :
    ∃ φ : V → ℤ, ∀ e : E, τ e ≡ φ (tgt e) - φ (src e) [ZMOD q] := by
  classical
  let relation := boundarySetoid src tgt
  let representative (v : V) := (Quotient.mk relation v).out
  have hex (v : V) : ∃ ε : E → ℤ,
      boundary src tgt ε = Pi.single v 1 - Pi.single (representative v) 1 :=
    Quotient.mk_out (s := relation) v
  let transport (v : V) := Classical.choose (hex v)
  have htransport (v : V) : boundary src tgt (transport v) =
      Pi.single v 1 - Pi.single (representative v) 1 := Classical.choose_spec (hex v)
  let evaluate := Fintype.linearCombination ℤ τ
  have hsingle (e : E) : evaluate (Pi.single e 1) = τ e := by
    dsimp only [evaluate]
    rw [Fintype.linearCombination_apply_single, one_smul]
  let φ (v : V) := evaluate (transport v)
  refine ⟨φ, fun e ↦ ?_⟩
  have hsame : representative (src e) = representative (tgt e) := by
    have h : relation (src e) (tgt e) := ⟨Pi.single e 1, boundary_single src tgt e⟩
    exact Quotient.out_inj.mpr (Quotient.eq.mpr h)
  let cycle : E → ℤ := Pi.single e 1 - (transport (tgt e) - transport (src e))
  have hcycle : boundary src tgt cycle = 0 := by
    dsimp only [cycle]
    rw [map_sub, map_sub, boundary_single, htransport (tgt e), htransport (src e), hsame]
    abel
  have hmod : evaluate cycle ≡ 0 [ZMOD q] := by
    simpa only [evaluate, Fintype.linearCombination_apply, smul_eq_mul] using
      hτ cycle ((isFlow_iff_boundary_eq_zero src tgt cycle).mpr hcycle)
  dsimp only [cycle] at hmod
  rw [map_sub, map_sub, hsingle] at hmod
  have h := hmod.add_right (φ (tgt e) - φ (src e))
  change τ e - (φ (tgt e) - φ (src e)) + (φ (tgt e) - φ (src e)) ≡
    0 + (φ (tgt e) - φ (src e)) [ZMOD q] at h
  rwa [sub_add_cancel, zero_add] at h

end PhiFin

theorem _root_.Fin.exists_forall_sub_sub_modEq_of_forall_flow_sum_mul_modEq_zero
    (n m : ℕ) (src tgt : Fin m → Fin n) (q : ℤ) (τ : Fin m → ℤ)
    (hτ : ∀ ε : Fin m → ℤ,
      (∀ i : Fin n, (∑ e, if src e = i then ε e else 0) = (∑ e, if tgt e = i then ε e else 0)) →
      (∑ e, ε e * τ e) ≡ 0 [ZMOD q]) :
    ∃ φ : Fin n → ℤ, ∀ e : Fin m, τ e ≡ φ (tgt e) - φ (src e) [ZMOD q] :=
  PhiFin.exists_potential src tgt q τ hτ

end Fin_exists_forall_sub_sub_modEq_of_forall_flow_sum_mul_modEq_zero
end AlgebraicCurves.Foundations.Algebra.Proofs
