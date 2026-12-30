/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Free.UniversalProperty
public import Mathlib.Topology.LocallyConstant.Algebra

/-!
# Separation of the generators

A clopen indicator with values in a nontrivial coefficient ring separates
any two points unless both have been prescribed to vanish. This proves
Ribes–Zalesskii, Lemma 5.2.1(b) for pointed and unpointed generators.
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace FreeModule

variable {R X : Type*} [Ring R] [TopologicalSpace X]
variable {M : Type*} [AddCommGroup M] [Module R M] [TopologicalSpace M]
variable {Z : Set X} {ι : X → M}
variable [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X]
  [TopologicalSpace R] [Nontrivial R]

variable (R) in
/-- Continuous coefficient functions separate points from closed sets. -/
theorem exists_separator (hz : IsClosed Z) {x : X} (hx : x ∉ Z) :
    ∃ f : X → R, Continuous f ∧ f x = 1 ∧ ∀ z ∈ Z, f z = 0 := by
  obtain ⟨V, hv, hxv, hvz⟩ := exists_isClopen_mem_of_isOpen hz.isOpen_compl hx
  refine ⟨LocallyConstant.charFn R hv, (LocallyConstant.charFn R hv).continuous,
    (LocallyConstant.charFn_eq_one R x hv).mpr hxv, ?_⟩
  exact fun z h ↦ (LocallyConstant.charFn_eq_zero R z hv).mpr fun h' ↦ hvz h' h

/-- Outside the vanishing subset, each generator is distinguished from every
other generator already by homomorphisms to the coefficient ring. -/
theorem HasLiftTo.separates (h : HasLiftTo R Z ι R) (hz : IsClosed Z)
    {x y : X} (hx : x ∉ Z) (hxy : x ≠ y) : ι x ≠ ι y := by
  have hn : x ∉ Z ∪ {y} := fun he ↦ he.elim hx hxy
  obtain ⟨f, hf, he, hz'⟩ := exists_separator R (hz.union isClosed_singleton) hn
  obtain ⟨F, hF, _⟩ := h f hf (fun z h ↦ hz' z (Or.inl h))
  intro hι
  apply one_ne_zero (α := R)
  rw [← he, ← hF, hι, hF]
  exact hz' y (Or.inr rfl)

/-- Equality of generators is exactly equality in the space collapsing the
vanishing set to one point. -/
theorem HasLiftTo.eq_iff (h : HasLiftTo R Z ι R) (hz : IsClosed Z)
    (hι : ∀ x ∈ Z, ι x = 0) {x y : X} :
    ι x = ι y ↔ x = y ∨ (x ∈ Z ∧ y ∈ Z) := by
  constructor
  · intro he
    by_cases hxy : x = y
    · exact Or.inl hxy
    exact Or.inr ⟨of_not_not fun hx ↦ h.separates hz hx hxy he,
      of_not_not fun hy ↦ h.separates hz hy (Ne.symm hxy) he.symm⟩
  · rintro (rfl | ⟨hx, hy⟩)
    · rfl
    · exact (hι x hx).trans (hι y hy).symm

/-- The generator map is injective for a free module, pointed or unpointed,
over a nontrivial ring. -/
theorem HasLiftTo.injective (h : HasLiftTo R Z ι R) (hs : Z.Subsingleton) :
    Function.Injective ι := by
  intro x y he
  by_contra hxy
  have hz := hs.finite.isClosed
  have hx : x ∈ Z := of_not_not fun hx ↦ h.separates hz hx hxy he
  have hy : y ∈ Z := of_not_not fun hy ↦ h.separates hz hy (Ne.symm hxy) he.symm
  exact hxy (hs hx hy)

end FreeModule

end CompletedGroupAlgebra
