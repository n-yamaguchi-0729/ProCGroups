/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.NormalSubgroups.Basis.WreathEvaluation
public import Nyll.ProCGroups.NormalSubgroups.Basis.WreathLabels
public import Nyll.ProCGroups.NormalSubgroups.Basis.WreathLift

/-!
# The finite lifting problem on conjugates of a summand

The action and the labels have one common wreath product lift.
Reading the identity coordinate on the closed normal closure gives
the desired extension on the whole collapsed product.
-/

@[expose] public section

namespace ProCGroups.NormalSubgroups

open FiniteGroupClass FreeProC ProC WreathProducts Generation FiniteGeneration
open Presentations SemidirectProduct Set

universe u

variable {Z : Type u} [TopologicalSpace Z] {X Y : Set Z} {z : Z}
  {C : FiniteGroupClass.{u}} {F G : Type u} [Group F] [TopologicalSpace F]
  [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [TotallyDisconnectedSpace G]
  {ι : Z → F} {a : X → G} {K : Type u} [Group K] [TopologicalSpace K] [DiscreteTopology K]

/-- Extension to a finite member of the formation for the marked
conjugate family. Only the first summand needs a marked inclusion. -/
theorem exists_finite_extension (hC : C.MelnikovFormation) (h : IsPointedCoproduct X Y z)
    [CompactSpace Y] (hι : IsEpimorphicallyPointedFreeProCGroupOn (C := C) Z z F ι)
    (ha : IsEpimorphicallyPointedFreeProCGroupOn (C := C) X ⟨z, h.left⟩ G a)
    (s : G →ₜ* F) (hs : ∀ x : X, s (a x) = ι x) (hK : C K)
    (φ : CollapsedProduct G (⟨z, h.right⟩ : Y) → K) (hc : Continuous φ)
    (hb : φ (CollapsedProduct.base G (⟨z, h.right⟩ : Y)) = 1)
    (hg : TopologicallyGenerates (range φ)) :
    ∃ f : closedNormalClosure (range (fun y : Y ↦ ι y)) →ₜ* K, ∀ r,
      f (conjugateLetter s (fun y : Y ↦ ι y)
        (y₀ := ⟨z, h.right⟩) hι.map_base r) = φ r := by
  obtain ⟨U, t, ht, ht₀, hgt, hv⟩ := exists_generating_labels ha.hasOpenNormalBasisInClass
    φ hc hb hg
  let Q := G ⧸ (U.val : Subgroup G)
  have : Finite Q := finite U.property
  have : Finite K := finite hK
  let π : G →ₜ* Q := U.quotientProj
  have hga : Subgroup.closure (range (π ∘ a)) = ⊤ := by
    rw [range_comp, ← topologicallyGenerates_iff_subgroupClosure_eq_top_of_discrete]
    exact topologicallyGenerates_image_of_continuousMonoidHom_surjective π
      U.quotientProj_surjective ha.generates_range
  obtain ⟨ρ, hr, hl⟩ := exists_wreathLift hC h hι hK U.property (π ∘ a)
    (π.continuous.comp ha.continuous_ι) (by rw [Function.comp_apply, ha.map_base, map_one])
    hga t ht ht₀ hgt
  have he : ρ.comp s = permutationalWreathProductInrContinuousHom.comp π := by
    apply ha.hom_ext
    intro x
    change ρ (s (a x)) = inr (π (a x))
    rw [hs]
    exact hr x
  let b (y : Y) := ι y
  have hρ (y : Y) : (ρ (b y)).right = 1 := by
    rw [show ρ (b y) = inl (t y) from hl y]
    rfl
  refine ⟨readLabel b ρ hρ, fun r ↦ ?_⟩
  obtain ⟨⟨g, y⟩, rfl⟩ := CollapsedProduct.surjective_mk _ r
  exact (readLabel_conjugate b ρ hρ s π t (fun x ↦ DFunLike.congr_fun he x) hl g y).trans (hv g y)

end ProCGroups.NormalSubgroups
