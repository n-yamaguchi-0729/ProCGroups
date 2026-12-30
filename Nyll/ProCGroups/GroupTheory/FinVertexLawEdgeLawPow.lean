/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.GroupTheory.FinSubSubModEqFlowSumMulModEqZero
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Data.Int.ModEq
public import Mathlib.LinearAlgebra.Prod

import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Choose
import Mathlib.Tactic.LinearCombination

/-! # Uniform powers in the vertex and edge laws

First take edge values modulo vertex coboundaries. The image of the resulting linear map
then records both the vertex law and the edge law modulo potentials. Stabilization in its
cokernel gives a uniform power, and lifting from the edge quotient recovers a potential.
-/

@[expose] public section

namespace AlgebraicCurves.Foundations.Algebra.Proofs
namespace Fin_exists_forall_vertexLaw_and_edgeLaw_pow_of_pow_add_of_modEq_of_forall_flow_sum_mul_eq
namespace TropJac

open Fin_exists_forall_sub_sub_modEq_of_forall_flow_sum_mul_modEq_zero.PhiFin
  (IsFlow boundary boundary_apply)

variable {n m : ℕ}

/-- The outgoing weight minus the incoming weight at each vertex. -/
def bd (src tgt : Fin m → Fin n) (σ : Fin m → ℤ) : Fin n → ℤ :=
  boundary tgt src σ

/-- The linear map sending a vertex potential to its differences along the edges. -/
def coboundary (src tgt : Fin m → Fin n) : (Fin n → ℤ) →ₗ[ℤ] (Fin m → ℤ) :=
  LinearMap.pi fun e ↦
    LinearMap.proj (R := ℤ) (φ := fun _ : Fin n ↦ ℤ) (tgt e) - LinearMap.proj (src e)

/-- The coboundary of a vertex potential, given by its target value minus its source value. -/
def cbd (src tgt : Fin m → Fin n) (β : Fin n → ℤ) : Fin m → ℤ := coboundary src tgt β

/-- The linear map multiplying each edge coordinate by its weight. -/
def weighted (w : Fin m → ℕ) : (Fin m → ℤ) →ₗ[ℤ] (Fin m → ℤ) :=
  LinearMap.pi fun e ↦ (w e : ℤ) • LinearMap.proj e

private theorem weighted_apply (w : Fin m → ℕ) (σ : Fin m → ℤ) (e : Fin m) :
    weighted w σ e = (w e : ℤ) * σ e := by
  change (w e : ℤ) • σ e = _
  rw [smul_eq_mul]

/-- The vertex boundary and the weighted edge values with a potential added. -/
def Lam (src tgt : Fin m → Fin n) (w : Fin m → ℕ) :
    ((Fin m → ℤ) × (Fin n → ℤ)) →ₗ[ℤ] ((Fin n → ℤ) × (Fin m → ℤ)) :=
  let edge := LinearMap.fst ℤ (Fin m → ℤ) (Fin n → ℤ)
  let vertex := LinearMap.snd ℤ (Fin m → ℤ) (Fin n → ℤ)
  ((boundary tgt src).comp edge).prod
    ((weighted w).comp edge + (coboundary src tgt).comp vertex)

theorem Lam_apply (src tgt : Fin m → Fin n) (w : Fin m → ℕ) (σ : Fin m → ℤ) (β : Fin n → ℤ) :
    Lam src tgt w (σ, β) = (bd src tgt σ, fun e => (w e : ℤ) * σ e + cbd src tgt β e) := by
  refine Prod.ext rfl (funext fun e ↦ ?_)
  change weighted w σ e + cbd src tgt β e = _
  rw [weighted_apply]

private def incoming (tgt : Fin m → Fin n) : (Fin m → ℤ) →ₗ[ℤ] (Fin n → ℤ) :=
  Fintype.linearCombination ℤ (fun e ↦ Pi.single (tgt e) 1)

private theorem incoming_apply (tgt : Fin m → Fin n) (σ : Fin m → ℤ) (i : Fin n) :
    incoming tgt σ i = ∑ e, if tgt e = i then σ e else 0 := by
  rw [incoming, Fintype.linearCombination_apply, Finset.sum_apply]
  simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, eq_comm]

private theorem vertexLaw_iff (src tgt : Fin m → Fin n) (c : ℤ) (d : Fin n → ℤ)
    (M σ : Fin m → ℤ) :
    (∀ i : Fin n, c * d i + (∑ e, if src e = i then σ e else 0) +
      (∑ e, if tgt e = i then c * M e - σ e else 0) = 0) ↔
      bd src tgt σ = c • (-(d + incoming tgt M)) := by
  rw [funext_iff]
  refine forall_congr' fun i ↦ ?_
  have hsum : (∑ e, if tgt e = i then c * M e - σ e else 0) =
      c * incoming tgt M i - incoming tgt σ i := by
    calc
      _ = incoming tgt (c • M - σ) i := by
        rw [incoming_apply]
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      _ = _ := by rw [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [hsum, incoming_apply tgt σ, bd, boundary_apply]
  simp only [Pi.smul_apply, Pi.neg_apply, Pi.add_apply, smul_eq_mul]
  constructor <;> intro h <;> linear_combination h

private theorem exists_range_power_bound {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] [IsNoetherian R W] (L : V →ₗ[R] W) (a : R) :
    ∃ N : ℕ, ∀ (j : ℕ) (x : W), a ^ j • x ∈ LinearMap.range L →
      a ^ N • x ∈ LinearMap.range L := by
  let f : Module.End R (W ⧸ LinearMap.range L) :=
    algebraMap R (Module.End R (W ⧸ LinearMap.range L)) a
  have hker (j : ℕ) (x : W) : (LinearMap.range L).mkQ x ∈ LinearMap.ker (f ^ j) ↔
      a ^ j • x ∈ LinearMap.range L := by
    have hpow : f ^ j = algebraMap R (Module.End R (W ⧸ LinearMap.range L)) (a ^ j) :=
      (map_pow (algebraMap R (Module.End R (W ⧸ LinearMap.range L))) a j).symm
    rw [LinearMap.mem_ker, hpow]
    change (a ^ j) • (LinearMap.range L).mkQ x = 0 ↔ _
    rw [← (LinearMap.range L).mkQ.map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  have : IsNoetherian R (W ⧸ LinearMap.range L) :=
    isNoetherian_of_surjective (LinearMap.range L).mkQ
      (LinearMap.range_eq_top.mpr (LinearMap.range L).mkQ_surjective)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (LinearMap.eventually_iSup_ker_pow_eq f)
  refine ⟨N, fun j x hx ↦ (hker N x).mp ?_⟩
  rw [← hN N le_rfl]
  exact le_iSup (fun k : ℕ ↦ LinearMap.ker (f ^ k)) j ((hker j x).mpr hx)

private def pairing (ε : Fin m → ℤ) : (Fin m → ℤ) →ₗ[ℤ] ℤ :=
  Fintype.linearCombination ℤ ε

private theorem pairing_apply (ε v : Fin m → ℤ) : pairing ε v = ∑ e, ε e * v e := by
  simp only [pairing, Fintype.linearCombination_apply, smul_eq_mul, mul_comm]

theorem
  _root_.Fin.exists_forall_vertexLaw_and_edgeLaw_pow_of_pow_add_of_modEq_of_forall_flow_sum_mul_eq
    (n m : ℕ) (src tgt : Fin m → Fin n) (w : Fin m → ℕ) (_hw : ∀ e, 0 < w e) (ℓ : ℕ) (hℓ : 1 < ℓ) :
    ∃ N : ℕ, ∀ (k : ℕ) (d : Fin n → ℤ) (M τ : Fin m → ℤ) (φ : Fin n → ℤ) (σ' : Fin m → ℤ),
      (∀ e : Fin m, τ e ≡ φ (tgt e) - φ (src e) [ZMOD ((ℓ : ℤ) ^ (k + N))]) →
      (∀ i : Fin n, (ℓ : ℤ) ^ (k + N) * d i + (∑ e, if src e = i then σ' e else 0) +
          (∑ e, if tgt e = i then (ℓ : ℤ) ^ (k + N) * M e - σ' e else 0) = 0) →
      (∀ ε : Fin m → ℤ,
        (∀ i : Fin n, (∑ e, if src e = i then ε e else 0) = (∑ e, if tgt e = i then ε e else 0)) →
        (∑ e, ε e * ((ℓ : ℤ) ^ (k + N) * τ e)) =
          ∑ e, ε e * ((ℓ : ℤ) ^ (k + N) * (w e : ℤ) * ((ℓ : ℤ) ^ (k + N) * M e - σ' e))) →
      ∃ (σ : Fin m → ℤ) (α : Fin n → ℤ),
        (∀ i : Fin n, (ℓ : ℤ) ^ N * d i + (∑ e, if src e = i then σ e else 0) +
            (∑ e, if tgt e = i then (ℓ : ℤ) ^ N * M e - σ e else 0) = 0) ∧
        (∀ e : Fin m, α (src e) + (ℓ : ℤ) ^ N * τ e =
            α (tgt e) + (ℓ : ℤ) ^ (k + N) * (w e : ℤ) * ((ℓ : ℤ) ^ N * M e - σ e)) := by
  classical
  let C := LinearMap.range (coboundary src tgt)
  let L : (Fin m → ℤ) →ₗ[ℤ] ((Fin n → ℤ) × ((Fin m → ℤ) ⧸ C)) :=
    (boundary tgt src).prod (C.mkQ.comp (weighted w))
  have hzero (v : Fin n → ℤ) : C.mkQ (coboundary src tgt v) = 0 := by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨v, rfl⟩
  obtain ⟨N, hN⟩ := exists_range_power_bound L (ℓ : ℤ)
  refine ⟨N, ?_⟩
  intro k d M τ φ σ' hτ hV hE
  let q : ℤ := (ℓ : ℤ) ^ (k + N)
  let p : ℤ := (ℓ : ℤ) ^ N
  have hq : q ≠ 0 := pow_ne_zero _ (Int.natCast_ne_zero.mpr (by omega))
  let t := τ - weighted w (q • M - σ')
  have hflow (ε : Fin m → ℤ) (hε : IsFlow src tgt ε) :
      (∑ e, ε e * t e) ≡ 0 [ZMOD 0] := by
    apply Int.modEq_zero_iff.mpr
    have hscaled : pairing ε (q • τ) = pairing ε (q • weighted w (q • M - σ')) := by
      simpa only [pairing_apply, Pi.smul_apply, Pi.sub_apply, weighted_apply, smul_eq_mul,
        mul_assoc]
        using hE ε hε
    have hcancel : pairing ε τ = pairing ε (weighted w (q • M - σ')) :=
      mul_left_cancel₀ hq (by simpa only [map_smul, smul_eq_mul] using hscaled)
    rw [← pairing_apply]
    change pairing ε (τ - weighted w (q • M - σ')) = 0
    rw [map_sub, hcancel, sub_self]
  obtain ⟨γ, hγ⟩ := Fin.exists_forall_sub_sub_modEq_of_forall_flow_sum_mul_modEq_zero
    n m src tgt 0 t hflow
  have hclass : C.mkQ t = 0 := by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨γ, funext fun e ↦ (Int.modEq_zero_iff.mp (hγ e)).symm⟩
  have hτclass : C.mkQ τ = C.mkQ (weighted w (q • M - σ')) := by
    change C.mkQ (τ - weighted w (q • M - σ')) = 0 at hclass
    rw [map_sub] at hclass
    exact sub_eq_zero.mp hclass
  have hr' (e : Fin m) : ∃ r : ℤ, φ (tgt e) - φ (src e) - τ e = q * r :=
    Int.modEq_iff_dvd.mp (hτ e)
  choose r hr using hr'
  have hφ : coboundary src tgt φ - τ = q • r := funext hr
  have hτlift : C.mkQ τ = -(q • C.mkQ r) := by
    have h := congrArg C.mkQ hφ
    rw [map_sub, hzero, zero_sub, map_smul] at h
    exact neg_eq_iff_eq_neg.mp h
  let z := r + weighted w M
  let x : (Fin n → ℤ) × ((Fin m → ℤ) ⧸ C) := (-(d + incoming tgt M), C.mkQ z)
  have hx : q • x ∈ LinearMap.range L := by
    refine ⟨σ', Prod.ext ((vertexLaw_iff src tgt q d M σ').mp hV) ?_⟩
    change C.mkQ (weighted w σ') = q • C.mkQ (r + weighted w M)
    rw [map_add, smul_add]
    rw [map_sub, map_smul, map_sub, map_smul, hτlift] at hτclass
    calc
      _ = (q • C.mkQ (weighted w M) - C.mkQ (weighted w σ')) + C.mkQ (weighted w σ') -
          (-(q • C.mkQ r)) := by rw [← hτclass]; abel
      _ = _ := by abel
  have hp : p • x ∈ LinearMap.range L := hN (k + N) x hx
  obtain ⟨σ, hσ⟩ := hp
  have hvertex : bd src tgt σ = p • (-(d + incoming tgt M)) := congrArg Prod.fst hσ
  have hedge : C.mkQ (weighted w σ) = p • C.mkQ z := congrArg Prod.snd hσ
  have hβ : p • z - weighted w σ ∈ C := by
    rw [← Submodule.Quotient.mk_eq_zero]
    change C.mkQ (p • z - weighted w σ) = 0
    rw [map_sub, map_smul, hedge, sub_self]
  obtain ⟨β, hβ⟩ := hβ
  refine ⟨σ, fun v ↦ p * φ v - q * β v, (vertexLaw_iff src tgt p d M σ).mpr hvertex, ?_⟩
  intro e
  have he := congrFun hβ e
  change β (tgt e) - β (src e) = (p • z - weighted w σ) e at he
  simp only [z, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, weighted_apply, smul_eq_mul] at he
  change (p * φ (src e) - q * β (src e)) + p * τ e =
    (p * φ (tgt e) - q * β (tgt e)) + q * (w e : ℤ) * (p * M e - σ e)
  linear_combination (-p) * hr e + q * he

end TropJac
end Fin_exists_forall_vertexLaw_and_edgeLaw_pow_of_pow_add_of_modEq_of_forall_flow_sum_mul_eq
end AlgebraicCurves.Foundations.Algebra.Proofs
