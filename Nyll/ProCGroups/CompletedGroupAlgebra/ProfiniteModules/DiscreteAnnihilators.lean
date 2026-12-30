/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.DiscreteSubmodules
public import Mathlib.RingTheory.Ideal.Maps

/-!
# Open annihilators in discrete modules

For noncommutative coefficients the annihilator of a single element is generally
only a left ideal. The annihilator of a submodule is two-sided. In a discrete
module over a compact ring every finite subset is killed by an open two-sided ideal.
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

variable {R : Type*} [Ring R] [TopologicalSpace R] {M : Type*} [AddCommGroup M]
  [TopologicalSpace M] [Module R M] [DiscreteTopology M]

/-- The annihilator of a finite discrete module is an open two-sided ideal. -/
theorem isOpen_moduleAnnihilator (R M : Type*) [Ring R] [TopologicalSpace R]
    [AddCommGroup M] [TopologicalSpace M] [Module R M] [DiscreteTopology M]
    [ContinuousSMul R M] [Finite M] : IsOpen (Module.annihilator R M : Set R) := by
  have he : (Module.annihilator R M : Set R) = ⋂ x : M, {r : R | r • x = 0} :=
    Set.ext fun r ↦ by rw [Set.mem_iInter]; exact Module.mem_annihilator
  rw [he]
  exact isOpen_iInter_of_finite fun x ↦ (isOpen_discrete ({0} : Set M)).preimage
    (continuous_id.smul (continuous_const (y := x)))

variable (R M) in
/-- On a discrete module the action is continuous precisely when each point
annihilator is open. -/
theorem continuousSMul_iff_isOpen_elementAnnihilator [IsTopologicalRing R] :
    ContinuousSMul R M ↔ ∀ x : M, IsOpen {r : R | r • x = 0} := by
  constructor
  · intro h x
    exact (isOpen_discrete ({0} : Set M)).preimage
      (continuous_id.smul (continuous_const (y := x)))
  · intro h
    refine ⟨continuous_prod_of_discrete_right.mpr fun x ↦ continuous_discrete_rng.mpr
      fun y ↦ isOpen_iff_forall_mem_open.mpr ?_⟩
    intro r hr
    change r • x = y at hr
    refine ⟨{a : R | (a - r) • x = 0}, ?_, (h x).preimage (continuous_sub_right r), ?_⟩
    · intro a ha
      change (a - r) • x = 0 at ha
      rw [sub_smul, sub_eq_zero, hr] at ha
      exact ha
    · change (r - r) • x = 0
      rw [sub_self, zero_smul]

variable [CompactSpace R] [IsTopologicalAddGroup M]

variable (R) in
/-- Every finite subset is killed by one open two-sided ideal. -/
theorem exists_open_ideal_annihilating [ContinuousSMul R M] {s : Set M} (hs : s.Finite) :
    ∃ I : Ideal R, I.IsTwoSided ∧ IsOpen (I : Set R) ∧
      ∀ r ∈ I, ∀ x ∈ s, r • x = 0 := by
  obtain ⟨N, hN, h⟩ := exists_finite_submodule_containing R hs
  refine ⟨Module.annihilator R N, inferInstance, isOpen_moduleAnnihilator R N, ?_⟩
  intro r hr x hx
  exact congrArg Subtype.val (Module.mem_annihilator.mp hr (⟨x, h hx⟩ : N))

variable (R M) in
/-- For compact coefficients, continuity can equally be tested by open two-sided
ideals killing cyclic submodules (Ribes–Zalesskii, proof of Lemma 5.1.1(a)). -/
theorem continuousSMul_iff_exists_open_ideal [IsTopologicalRing R] :
    ContinuousSMul R M ↔ ∀ x : M, ∃ I : Ideal R,
      I.IsTwoSided ∧ IsOpen (I : Set R) ∧ ∀ r ∈ I, r • x = 0 := by
  constructor
  · intro h x
    obtain ⟨I, ht, ho, he⟩ := exists_open_ideal_annihilating R (Set.finite_singleton x)
    exact ⟨I, ht, ho, fun r hr ↦ he r hr x rfl⟩
  · intro h
    apply (continuousSMul_iff_isOpen_elementAnnihilator R M).mpr
    intro x
    obtain ⟨I, _, ho, he⟩ := h x
    rw [isOpen_iff_forall_mem_open]
    intro r hr
    change r • x = 0 at hr
    refine ⟨(fun a ↦ a - r) ⁻¹' I, ?_, ho.preimage (continuous_sub_right r), ?_⟩
    · intro a ha
      have hz := he (a - r) ha
      rw [sub_smul, hr, sub_zero] at hz
      exact hz
    · change r - r ∈ I
      rw [sub_self]
      exact I.zero_mem

end CompletedGroupAlgebra
