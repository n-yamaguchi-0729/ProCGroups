/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.GroupActions.EnoughGroupInjectives

/-!
# Injective discrete group modules as retracts

Embedding into coinduced functions on a divisible group gives a concrete
retraction test for injectivity. A retraction solves extension problems
of arbitrary size by passage to coinduction.
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace GroupModule

universe v w

variable {G M : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M] [DistribMulAction G M]
  [ContinuousSMul G M]

/-- If the canonical embedding splits, all discrete group-module
extension problems have solutions. -/
theorem extension_of_retraction
    {A B : Type*} [AddCommGroup A] [AddCommGroup B] [TopologicalSpace A]
  [TopologicalSpace B] [DiscreteTopology B] [DistribMulAction G A]
  [DistribMulAction G B] [ContinuousSMul G B]
    (r : Hom G (Coinduced G (DivisiblePower M)) M)
    (hr : Function.LeftInverse r.val (injectiveEmbedding G M).val)
    (i : Hom G A B) (hi : Function.Injective i.val) (f : Hom G A M) :
    ∃ u : Hom G B M, u.comp i = f := by
  obtain ⟨g, hg⟩ := Coinduced.extension i hi ((injectiveEmbedding G M).comp f)
  refine ⟨r.comp g, Hom.ext fun x ↦ ?_⟩
  exact (congrArg (fun a : Hom G A (Coinduced G (DivisiblePower M)) ↦ r.val (a.val x)) hg).trans
    (hr (f.val x))

variable [CompactSpace G]

/-- A discrete group module is injective precisely when the canonical
embedding in coinduced functions splits equivariantly. -/
theorem isInjective_iff_retraction :
    IsInjective.{v} G M ↔ ∃ r : Hom G (Coinduced G (DivisiblePower M)) M,
      Function.LeftInverse r.val (injectiveEmbedding G M).val := by
  constructor
  · intro h
    obtain ⟨r, hr⟩ := h M _ (injectiveEmbedding G M) (injectiveEmbedding_injective G M)
      (identity G M)
    exact ⟨r, fun x ↦ congrArg (fun a : Hom G M M ↦ a.val x) hr⟩
  · rintro ⟨r, hr⟩ A B _ _ _ _ _ _ _ _ _ _ i hi f
    exact extension_of_retraction r hr i hi f

/-- A discrete injective module solves diagrams with test objects in any
universe. -/
theorem IsInjective.changeUniverse (h : IsInjective.{v} G M) : IsInjective.{w} G M := by
  obtain ⟨r, hr⟩ := isInjective_iff_retraction.mp h
  intro A B _ _ _ _ _ _ _ _ _ _ i hi f
  exact extension_of_retraction r hr i hi f

end GroupModule

end CompletedGroupAlgebra
