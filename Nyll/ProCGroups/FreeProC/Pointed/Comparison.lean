/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.Basic

/-!
# Comparison of pointed free pro-C groups

The lifting property for generating maps is enough for comparison
of any two realizations, without a subgroup-closure hypothesis.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.FreeProC.IsEpimorphicallyPointedFreeProCGroupOn

open FiniteGroupClass Generation ProC

universe u

variable {C : FiniteGroupClass.{u}} {X : Type u} [TopologicalSpace X] {x₀ : X}
    {F : Type u} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    {ι : X → F} (hι : IsEpimorphicallyPointedFreeProCGroupOn (C := C) X x₀ F ι)

include hι in
/-- Morphisms out of a pointed free group are determined on the
pointed generating space. -/
theorem hom_ext {H : Type*} [Group H] [TopologicalSpace H] [T2Space H]
    {f g : F →ₜ* H} (h : ∀ x, f (ι x) = g (ι x)) : f = g := by
  apply continuousMonoidHom_ext_of_topologicallyGenerates hι.generates_range
  rintro _ ⟨x, rfl⟩
  exact h x

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (hG : HasOpenNormalBasisInClass C G) (φ : X → G) (hφ : Continuous φ) (hb : φ x₀ = 1)
    (hg : TopologicallyGenerates (Set.range φ))

/-- The continuous lift of a pointed generating map. -/
def lift : F →ₜ* G :=
  let h := (hι.existsUnique_lift hG φ hφ hb hg).exists
  ⟨h.choose, h.choose_spec.1⟩

/-- The lift agrees with the map on all letters. -/
@[simp]
theorem lift_apply (x : X) : hι.lift hG φ hφ hb hg (ι x) = φ x :=
  (hι.existsUnique_lift hG φ hφ hb hg).exists.choose_spec.2 x

/-- Lifts of generating maps are epimorphisms. -/
theorem lift_surjective : Function.Surjective (hι.lift hG φ hφ hb hg) := by
  apply continuousMonoidHom_surjective_of_topologicallyGenerates_subset_range _ hg
  rintro _ ⟨x, rfl⟩
  exact ⟨ι x, hι.lift_apply hG φ hφ hb hg x⟩

variable {κ : X → G} (hκ : IsEpimorphicallyPointedFreeProCGroupOn (C := C) X x₀ G κ)

/-- The homomorphism comparing two realizations of the same free
group on a pointed space. -/
def comparison : F →ₜ* G :=
  hι.lift hκ.hasOpenNormalBasisInClass κ hκ.continuous_ι hκ.map_base hκ.generates_range

/-- Comparison maps respect the markings. -/
@[simp]
theorem comparison_apply (x : X) : hι.comparison hκ (ι x) = κ x :=
  hι.lift_apply _ _ _ _ _ x

/-- Comparison in opposite directions gives inverse maps. -/
theorem comparison_leftInverse : Function.LeftInverse (hκ.comparison hι) (hι.comparison hκ) := by
  have he : (hκ.comparison hι).comp (hι.comparison hκ) = ContinuousMonoidHom.id F := by
    apply hι.hom_ext
    intro x
    change hκ.comparison hι (hι.comparison hκ (ι x)) = ι x
    rw [comparison_apply, comparison_apply]
  exact fun y ↦ DFunLike.congr_fun he y

/-- **Ribes–Zalesskii, Proposition 3.3.2, uniqueness.** The marked
pointed free pro-\(C\) group is unique up to continuous group isomorphism. -/
def equiv : F ≃ₜ* G where
  toFun := hι.comparison hκ
  invFun := hκ.comparison hι
  left_inv := hι.comparison_leftInverse hκ
  right_inv := hκ.comparison_leftInverse hι
  map_mul' := map_mul _
  continuous_toFun := (hι.comparison hκ).continuous
  continuous_invFun := (hκ.comparison hι).continuous

/-- The canonical equivalence respects the pointed generators. -/
@[simp]
theorem equiv_apply (x : X) : hι.equiv hκ (ι x) = κ x := hι.comparison_apply hκ x

end ProCGroups.FreeProC.IsEpimorphicallyPointedFreeProCGroupOn
