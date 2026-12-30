/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Profinite.FrobeniusStabilization

/-!
# Recognizing a Frobenius group from a cofinal family of finite quotients

The order of the images of a compatible complement is constant below
a fixed stage. Its prime divisors give a single Hall condition. To
recover isolation, refine the quotient until the conjugated element
is nontrivial and detect membership using closedness.
-/

@[expose] public section

namespace ProCGroups

open ProC.OpenNormalSubgroup _root_.Subgroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]
  {H : Subgroup G} {U₀ : OpenNormalSubgroup G}

/-- Isolation is detected on any tail of the open normal quotients. -/
theorem isIsolatedSubgroup_of_isolated_images (hc : IsClosed (H : Set G))
    (hi : ∀ U ≤ U₀, IsIsolatedSubgroup (H.map (quotientProj U).toMonoidHom)) :
    IsIsolatedSubgroup H := by
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    exact (hi U₀ le_rfl).ne_bot (map_bot _)
  · rintro rfl
    exact (hi U₀ le_rfl).ne_top (map_top_of_surjective _ (quotientProj_surjective U₀))
  · intro x g hx hn hg
    obtain ⟨V, hv⟩ := not_forall.mp (mt eq_of_forall_quotientProj_eq hn)
    apply (mem_closed_iff_forall_openNormal_quotient hc).mpr
    intro W
    let U := W ⊓ V ⊓ U₀
    have hw : U ≤ W := inf_le_left.trans inf_le_left
    have hv' : U ≤ V := inf_le_left.trans inf_le_right
    have hn' : quotientProj U x ≠ 1 := fun he ↦ hv
      (congrArg (transition (U := U) (V := V) hv') (he.trans (map_one (quotientProj U)).symm))
    have hm : (quotientProj U).toMonoidHom g ∈ H.map (quotientProj U).toMonoidHom :=
      (hi U inf_le_right).conjugator (mem_map_of_mem _ hx) hn' (by
        simpa only [map_mul, map_inv] using mem_map_of_mem (quotientProj U).toMonoidHom hg)
    obtain ⟨a, ha, he⟩ := hm
    exact ⟨a, ha, congrArg (transition (U := U) (V := W) hw) he⟩

omit [T2Space G] in
/-- A closed subgroup isolated in all sufficiently fine finite quotients
is Hall for the primes dividing the order at any one of those stages. -/
theorem isProfiniteHall_of_isolated_images (hc : IsClosed (H : Set G))
    (hi : ∀ U ≤ U₀, IsIsolatedSubgroup (H.map (quotientProj U).toMonoidHom)) :
    IsProfiniteHall {p | p ∣ Nat.card (H.map (quotientProj U₀).toMonoidHom)} H := by
  apply (isProfiniteHall_iff hc).mpr
  intro W
  let V := W ⊓ U₀
  have hv := hi V inf_le_right
  let f := transition (U := V) (V := U₀) inf_le_right
  have he : (H.map (quotientProj V).toMonoidHom).map f.toMonoidHom =
      H.map (quotientProj U₀).toMonoidHom := by rw [H.map_map]; rfl
  have he' := hv.card_map_eq_of_ne_top f (transition_surjective inf_le_right)
    (he.symm ▸ (hi U₀ le_rfl).ne_top)
  rw [he] at he'
  have ht := hv.isFiniteHall.map (transition (U := V) (V := W) inf_le_left).toMonoidHom
    (transition_surjective inf_le_left)
  rw [Subgroup.map_map, ← he'] at ht
  exact ht

/-- Cofinal Frobenius quotients yield an isolated Hall subgroup. -/
theorem HasCofinalFrobeniusQuotients.isProfiniteFrobenius
    (h : HasCofinalFrobeniusQuotients G) : IsProfiniteFrobenius G := by
  obtain ⟨H, U₀, hc, hi⟩ := h.exists_isolated_images
  exact ⟨_, H, isProfiniteHall_of_isolated_images hc hi,
    isIsolatedSubgroup_of_isolated_images hc hi⟩

end ProCGroups
