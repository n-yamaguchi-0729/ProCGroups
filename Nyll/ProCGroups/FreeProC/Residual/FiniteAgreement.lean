/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Completion.ResidualCriteria
public import Nyll.ProCGroups.FreeProC.Pointed.AbstractBasis

/-!
# Finite agreement on an arbitrary subset of the pointed generators

A word on an alphabet `Y` can be separated using residuality for
`FreeGroup Y` itself. There is no need to require residuality in
the smaller ranks.
-/

@[expose] public section

namespace ProCGroups.FreeProC.IsEpimorphicallyPointedFreeProCGroupOn

open FiniteGroupClass Generation ProC

universe u

variable {C : FiniteGroupClass.{u}} {X : Type u} [TopologicalSpace X] {x₀ : X}
    {F : Type u} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    {ι : X → F} (hι : IsEpimorphicallyPointedFreeProCGroupOn (C := C) X x₀ F ι)

open Completion

variable [T1Space X] [ZeroDimensionalSpace X]
    {Y : Type u} (e : Y ↪ X) (he : ∀ y, e y ≠ x₀) (hC : C.Formation)

include hι he hC

/-- An abstract finite quotient of the free group on selected letters
can be imitated on any finite subset by a continuous quotient. -/
theorem exists_finite_agreement
    {Q : Type u} [Group Q] [TopologicalSpace Q] [DiscreteTopology Q] (hQ : C Q)
    (q : FreeGroup Y →* Q) (hq : Function.Surjective q) {s : Set Y} (hs : s.Finite) :
    ∃ f : F →ₜ* Q, Function.Surjective f ∧ ∀ y ∈ s, f (ι (e y)) = q (FreeGroup.of y) := by
  have : Finite Q := C.finite hQ
  let a := q ∘ FreeGroup.of
  have heq : FreeGroup.lift a = q := FreeGroup.ext_hom _ _ fun _ ↦ FreeGroup.lift_apply_of
  have hg : TopologicallyGenerates (Set.range a) := by
    rw [topologicallyGenerates_iff_dense, ← FreeGroup.range_lift_eq_closure, heq,
      MonoidHom.range_eq_top.mpr hq]
    exact dense_univ
  let rep := fun z : Set.range a ↦ z.property.choose
  let t := s ∪ Set.range rep
  have : Finite t := (hs.union (Set.finite_range rep)).to_subtype
  let d := (Function.Embedding.subtype (· ∈ t)).trans e
  have ht : TopologicallyGenerates (Set.range fun y : t ↦ a y.val) := by
    apply topologicallyGenerates_mono hg
    intro z hz
    exact ⟨⟨rep ⟨z, hz⟩, Or.inr ⟨⟨z, hz⟩, rfl⟩⟩, hz.choose_spec⟩
  obtain ⟨f, hf, hf'⟩ := hι.exists_projection d (fun i ↦ he i.val)
    (HasOpenNormalBasisInClass.of_finite_discrete hC.quotientClosed hQ) _ ht
  exact ⟨f, hf, fun y hy ↦ hf' ⟨y, Or.inl hy⟩⟩

/-- Residuality at the actual cardinality of a subfamily suffices to
show that the corresponding free abstract group embeds. -/
theorem injective_lift_of_residually (hr : hC.quotients.IsResiduallyC (G := FreeGroup Y)) :
    Function.Injective (FreeGroup.lift (ι ∘ e)) := by
  rw [injective_iff_map_eq_one]
  intro w hw
  by_contra hn
  obtain ⟨Q, _, hQ, q, hq, hneq⟩ := (isResiduallyC_iff_forall_epimorphism hC).mp hr w hn
  let : TopologicalSpace Q := ⊥
  have : DiscreteTopology Q := ⟨rfl⟩
  obtain ⟨s, hs, v, rfl⟩ := exists_finite_alphabet w
  obtain ⟨f, _, hf⟩ := hι.exists_finite_agreement e he hC hQ q hq hs
  let j := FreeGroup.map (fun x : s ↦ x.val)
  have h : q.comp j =
      f.toMonoidHom.comp ((FreeGroup.lift (ι ∘ e)).comp j) := by
    apply FreeGroup.ext_hom
    intro x
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, MonoidHom.comp_apply,
      show j (FreeGroup.of x) = FreeGroup.of x.val from FreeGroup.map.of,
      FreeGroup.lift_apply_of]
    exact (hf x.val x.property).symm
  exact hneq ((DFunLike.congr_fun h v).trans ((congrArg f hw).trans (map_one f)))

end ProCGroups.FreeProC.IsEpimorphicallyPointedFreeProCGroupOn
