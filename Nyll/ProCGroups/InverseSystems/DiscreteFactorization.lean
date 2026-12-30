/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.InverseSystems.FiniteStageFactorization
public import Nyll.ProCGroups.InverseSystems.GroupUniversalProperty

/-!
# Discrete targets for inverse limits of profinite spaces and groups

Ribes–Zalesskii, Lemma 1.1.16. Compactness allows arbitrary discrete
targets by passing to the finite image. An empty limit of compact
Hausdorff spaces has an empty stage, which covers the case of a map to
the empty discrete space.
-/

@[expose] public section

namespace ProCGroups.InverseSystems.InverseSystem

variable {I : Type*} [Preorder I] (S : InverseSystem (I := I))
  [∀ i, CompactSpace (S.X i)] [∀ i, T2Space (S.X i)]
  (hdir : Directed (· ≤ ·) (id : I → I))

include hdir

/-- Emptiness of a compact Hausdorff inverse limit is witnessed at a stage. -/
theorem isEmpty_inverseLimit_iff :
    IsEmpty S.inverseLimit ↔ ∃ i, IsEmpty (S.X i) := by
  constructor
  · intro he
    by_contra hs
    have h (i : I) : Nonempty (S.X i) :=
      by_contra fun hi ↦ hs ⟨i, not_nonempty_iff.mp hi⟩
    exact not_nonempty_iff.mpr he (S.nonempty_inverseLimit hdir)
  · rintro ⟨i, hi⟩
    exact ⟨fun x ↦ isEmptyElim (S.projection i x)⟩

variable [Nonempty I] [∀ i, TotallyDisconnectedSpace (S.X i)]

/-- A continuous map to a discrete space factors continuously through a
single stage. No surjectivity of either the map or the transitions is needed. -/
theorem factors_through_projection_discrete
    {Y : Type*} [TopologicalSpace Y] [DiscreteTopology Y]
    (ρ : S.inverseLimit → Y) (hρ : Continuous ρ) :
    ∃ k : I, ∃ f : S.X k → Y, Continuous f ∧ ρ = f ∘ S.projection k := by
  cases isEmpty_or_nonempty S.inverseLimit with
  | inl he =>
    obtain ⟨i, hi⟩ := (S.isEmpty_inverseLimit_iff hdir).mp he
    exact ⟨i, isEmptyElim, continuous_iff_continuousAt.mpr fun x ↦ isEmptyElim x,
      funext fun x ↦ isEmptyElim x⟩
  | inr hn =>
    have : Finite (Set.range ρ) := (isCompact_range hρ).finite_of_discrete.to_subtype
    obtain ⟨i, f, hf, he⟩ := S.factors_through_projection_finite hdir
      (fun x ↦ (⟨ρ x, x, rfl⟩ : Set.range ρ)) (hρ.subtype_mk _)
    exact ⟨i, Subtype.val ∘ f, continuous_subtypeVal.comp hf,
      funext fun x ↦ congrArg Subtype.val (congrFun he x)⟩

/-- The group-homomorphism version with a bundled continuous lift. -/
theorem factors_through_projection_discrete_group_hom
    [∀ i, Group (S.X i)] [IsGroupSystem S] [∀ i, IsTopologicalGroup (S.X i)]
    {H : Type*} [Group H] [TopologicalSpace H] [DiscreteTopology H]
    (β : S.inverseLimit →ₜ* H) :
    ∃ k : I, ∃ f : S.X k →ₜ* H, β = f.comp (S.groupProjection k) := by
  let b := β.toMonoidHom
  have : Finite b.range := (isCompact_range β.continuous_toFun).finite_of_discrete.to_subtype
  have hb : Continuous b.rangeRestrict :=
    β.continuous_toFun.subtype_mk fun x ↦ ⟨x, rfl⟩
  obtain ⟨i, f, hf, he⟩ := S.factors_through_projection_finite_group_hom hdir b.rangeRestrict hb
  refine ⟨i, ⟨b.range.subtype.comp f, continuous_subtypeVal.comp hf⟩, ?_⟩
  exact ContinuousMonoidHom.ext fun x ↦ congrArg Subtype.val (congrFun he x)

end ProCGroups.InverseSystems.InverseSystem
