/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/


module

public import Nyll.ProCGroups.Abelian.PowerQuotientAction
public import Nyll.ProCGroups.Abelian.PrimeToPowerQuotient
public import Nyll.ProCGroups.Generation.Basic
public import Mathlib.Topology.Algebra.OpenSubgroup

/-! # Open kernel of the action on an actual finite power quotient -/

@[expose] public section

noncomputable section

open ProCGroups.Generation
open scoped Topology

namespace ProCGroups.Abelian

/-- The action induced on a finite power quotient has an open kernel.
The hypothesis on continuity concerns the action at original elements. -/
theorem exists_openSubgroup_fixing_powerQuotient
    {G A : Type*} [Group G] [TopologicalSpace G]
    [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A] [CompactSpace A] [T2Space A]
    (n : ℕ) [Finite (A ⧸ (powMonoidHom (α := A) n).range)]
    (ρ : G →* MulAut A) (hρ : ∀ a : A, Continuous fun g : G => ρ g a) :
    ∃ H : OpenSubgroup G, ∀ (g : G), g ∈ H → ∀ a : A,
      QuotientGroup.mk' ((powMonoidHom (α := A) n).range) (ρ g a) =
        QuotientGroup.mk' ((powMonoidHom (α := A) n).range) a := by
  let P := (powMonoidHom (α := A) n).range
  let B := A ⧸ P
  let q := QuotientGroup.mk' P
  let σ := (powerQuotientAction n).comp ρ
  have hQ : Continuous q := QuotientGroup.continuous_mk
  let : IsClosed (P : Set A) := isClosed_powMonoidHom_range_of_compact A n
  let : T2Space B := inferInstance
  let : DiscreteTopology B := inferInstance
  let a : B → A := Function.surjInv (QuotientGroup.mk'_surjective P)
  have ha : Function.RightInverse a q := Function.rightInverse_surjInv _
  have hσ (g : G) (b : B) : (σ g) b = q (ρ g (a b)) :=
    (congrArg (σ g) (ha b).symm).trans (powerQuotientAction_mk n (ρ g) (a b))
  have hOpen : IsOpen (σ.ker : Set G) := by
    have hset : (σ.ker : Set G) = ⋂ b : B, {g : G | q (ρ g (a b)) = b} := by
      ext g
      rw [Set.mem_iInter]
      change σ g = 1 ↔ ∀ b : B, q (ρ g (a b)) = b
      constructor
      · intro hg b
        rw [← hσ, hg]
        rfl
      · intro hg
        apply MulEquiv.ext
        intro b
        exact (hσ g b).trans (hg b)
    rw [hset]
    exact isOpen_iInter_of_finite fun b =>
      (isOpen_discrete ({b} : Set B)).preimage (hQ.comp (hρ (a b)))
  refine ⟨⟨σ.ker, hOpen⟩, fun g hg a₀ => ?_⟩
  have h : σ g = 1 := hg
  exact (powerQuotientAction_mk n (ρ g) a₀).symm.trans
    (congrArg (fun z : MulAut B => z (q a₀)) h)

/-- If the topological generator acts trivially on the power quotient then
every element acts trivially, via the continuous action at its representatives. -/
theorem powerQuotientAction_trivial_of_topologicallyGenerates
    {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A] [CompactSpace A] [T2Space A]
    (n : ℕ) (ρ : G →* MulAut A) (hρ : ∀ a : A, Continuous fun g : G => ρ g a)
    (γ : G) (hγ : TopologicallyGenerates ({γ} : Set G)) :
    let q := QuotientGroup.mk' (powMonoidHom (α := A) n).range
    (∀ a : A, q (ρ γ a) = q a) → ∀ (g : G) (a : A), q (ρ g a) = q a := by
  intro q h fix a
  let P := (powMonoidHom (α := A) n).range
  let B := A ⧸ P
  let σ := (powerQuotientAction n).comp ρ
  let _ : IsClosed (P : Set A) := isClosed_powMonoidHom_range_of_compact A n
  let _ : T2Space B := inferInstance
  have hker (g : G) : g ∈ σ.ker ↔ ∀ a : A, q (ρ g a) = q a := by
    constructor
    · intro hg a
      change σ g = 1 at hg
      rw [← powerQuotientAction_mk, ← show σ g = powerQuotientAction n (ρ g) from rfl, hg]
      rfl
    · intro h
      change σ g = 1
      apply MulEquiv.ext
      intro b
      obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective P b
      exact (powerQuotientAction_mk n (ρ g) a).trans (h a)
  have hc : IsClosed (σ.ker : Set G) := by
    have hset : (σ.ker : Set G) = ⋂ a : A, {g : G | q (ρ g a) = q a} := by
      ext g
      rw [Set.mem_iInter]
      exact hker g
    rw [hset]
    have hQ : Continuous q := QuotientGroup.continuous_mk
    exact isClosed_iInter fun a => isClosed_eq (hQ.comp (hρ a)) continuous_const
  have hle : Subgroup.closure ({γ} : Set G) ≤ σ.ker :=
    (Subgroup.closure_le (K := σ.ker)).mpr (Set.singleton_subset_iff.mpr ((hker γ).mpr h))
  have htop : (⊤ : Subgroup G) ≤ σ.ker := by
    rw [← hγ]
    exact Subgroup.topologicalClosure_minimal _ hle hc
  exact (hker fix).mp (htop (Subgroup.mem_top fix)) a

end ProCGroups.Abelian
