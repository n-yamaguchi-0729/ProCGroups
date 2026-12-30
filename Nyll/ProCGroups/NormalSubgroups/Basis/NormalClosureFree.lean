/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.Pointed.FiniteLifting
public import Nyll.ProCGroups.FreeProC.Pointed.Lifting
public import Nyll.ProCGroups.NormalSubgroups.Basis.FiniteExtensions
public import Nyll.ProCGroups.ProC.Subgroups.Normal

/-!
# A pointed free basis for the closed normal closure of a summand

Use the finite lifting criterion and wreath products. For a Melnikov
formation we keep track of the inclusion of the first pointed basis.
In the subgroup-closed case the inclusion is automatic.
-/

@[expose] public section

namespace ProCGroups.NormalSubgroups

open FiniteGroupClass FreeProC ProC Generation Presentations Set

universe u

variable {Z : Type u} [TopologicalSpace Z] {X Y : Set Z} {z : Z}
  {C : FiniteGroupClass.{u}} {F G : Type u} [Group F] [TopologicalSpace F]
  [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [TotallyDisconnectedSpace G] {ι : Z → F} {a : X → G}

instance compactSpace_closedNormalClosure (R : Set F) :
    CompactSpace (closedNormalClosure R) :=
  (closedNormalClosure_isClosed R).isClosedEmbedding_subtypeVal.compactSpace

variable (h : IsPointedCoproduct X Y z)
  (hι : IsEpimorphicallyPointedFreeProCGroupOn (C := C) Z z F ι)
  (ha : IsEpimorphicallyPointedFreeProCGroupOn (C := C) X ⟨z, h.left⟩ G a)
  (s : G →ₜ* F)

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] in
include h hι in
/-- The first factor together with the remaining letters generates the full group. -/
theorem generates_union_summand (hs : ∀ x : X, s (a x) = ι x) :
    TopologicallyGenerates (range s ∪ range (fun y : Y ↦ ι y)) := by
  apply topologicallyGenerates_mono hι.generates_range
  rintro _ ⟨w, rfl⟩
  rcases (show w ∈ X ∪ Y from h.cover.symm ▸ mem_univ _) with hw | hw
  · exact .inl ⟨a ⟨w, hw⟩, hs ⟨w, hw⟩⟩
  · exact .inr ⟨⟨w, hw⟩, rfl⟩

include ha

/-- **Ribes–Zalesskii, Theorem 8.1.3, freeness.** The closed normal
closure of the second summand is free on the product of the first free
factor with the second space, collapsed along the basepoint slice. -/
theorem pointedFree_conjugateLetter [CompactSpace Y] (hC : C.MelnikovFormation)
    (hs : ∀ x : X, s (a x) = ι x) :
    IsEpimorphicallyPointedFreeProCGroupOn (C := C) _
      (CollapsedProduct.base G (⟨z, h.right⟩ : Y))
      (closedNormalClosure (range (fun y : Y ↦ ι y)))
      (conjugateLetter s (fun y : Y ↦ ι y) (y₀ := ⟨z, h.right⟩) hι.map_base) := by
  refine IsEpimorphicallyPointedFreeProCGroupOn.of_finite_lifts hC.formation
    (hι.hasOpenNormalBasisInClass.of_normalSubgroup hC.normalSubgroupClosed _)
    (continuous_conjugateLetter _ _ _ (hι.continuous_ι.comp continuous_subtypeVal))
    (conjugate_base _ (fun y : Y ↦ ι y) (y₀ := ⟨z, h.right⟩) hι.map_base 1)
    (generates_conjugateLetter _ _ _ (generates_union_summand h hι s hs)) ?_
  intro K _ _ _ hK φ hc hb hg
  exact exists_finite_extension hC h hι ha s hs hK φ hc hb hg

/-- For an extension-closed variety no additional choice or hypothesis
on the inclusion of the first summand is necessary. -/
theorem pointedFree_normalClosure [CompactSpace Z] [T2Space Z] (hC : C.FullFormation) :
    ∃ s : G →ₜ* F, (∀ x : X, s (a x) = ι x) ∧
      IsEpimorphicallyPointedFreeProCGroupOn (C := C) _
        (CollapsedProduct.base G (⟨z, h.right⟩ : Y))
        (closedNormalClosure (range (fun y : Y ↦ ι y)))
        (conjugateLetter s (fun y : Y ↦ ι y) (y₀ := ⟨z, h.right⟩) hι.map_base) := by
  have : CompactSpace Y := h.symm.isClosed_left.isClosedEmbedding_subtypeVal.compactSpace
  have hv : C.Variety :=
    ⟨hC.subgroupClosed, hC.quotientClosed, hC.melnikovFormation.formation.finiteProductClosed⟩
  obtain ⟨s, hs, _⟩ := ha.existsUnique_lift_of_variety hι.hasOpenNormalBasisInClass
    (fun x : X ↦ ι x) (hι.continuous_ι.comp continuous_subtypeVal) hι.map_base hv
  exact ⟨s, hs, pointedFree_conjugateLetter h hι ha s hC.melnikovFormation hs⟩

end ProCGroups.NormalSubgroups
