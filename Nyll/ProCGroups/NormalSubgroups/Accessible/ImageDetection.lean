/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.NormalSubgroups.Accessible.NormalClosureSeries
public import Nyll.ProCGroups.NormalSubgroups.Accessible.FiniteImages

/-!
# Detecting the intersection of the normal closure series

A subnormal overgroup of a discrete image of H contains the image
of some finite stage of the series. The compact profinite case then
gives equality with the intersection by separation using quotients.
-/

@[expose] public section

namespace ProCGroups.NormalSubgroups

open _root_.Subgroup Order Ordinal

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] {H : Subgroup G}

open ProC.OpenNormalSubgroup

/-- An upper bound by a subnormal subgroup of a discrete target is
already valid at a finite stage of the normal closure series. -/
theorem exists_normalClosureSeries_map_le {Q : Type*} [Group Q] [TopologicalSpace Q]
    [DiscreteTopology Q] {S : Subgroup Q} (f : G →ₜ* Q)
    (hs : S.IsSubnormal) (h : H.map f.toMonoidHom ≤ S) :
    ∃ n, (normalClosureSeries H n).map f.toMonoidHom ≤ S := by
  induction hs with
  | top => exact ⟨0, le_top⟩
  | step S T hst _ hn ih =>
    obtain ⟨n, he⟩ := ih (h.trans hst)
    have hnorm := (normal_subgroupOf_iff_le_normalizer hst).mp hn
    refine ⟨n + 1, map_le_iff_le_comap.mpr (closedNormalClosureIn_le
      (map_le_iff_le_comap.mp h) ((isClosed_discrete (S : Set Q)).preimage f.continuous) ?_)⟩
    exact (map_le_iff_le_comap.mp (he.trans hnorm)).trans (le_normalizer_comap _)

/-- In a discrete target with subnormal image, all sufficiently late
terms have exactly that image. -/
theorem normalClosureSeries_map_stabilizes {Q : Type*} [Group Q] [TopologicalSpace Q]
    [DiscreteTopology Q] (f : G →ₜ* Q) (h : (H.map f.toMonoidHom).IsSubnormal) :
    ∃ n, ∀ m ≥ n, (normalClosureSeries H m).map f.toMonoidHom = H.map f.toMonoidHom := by
  obtain ⟨n, hn⟩ := exists_normalClosureSeries_map_le (H := H) f h le_rfl
  exact ⟨n, fun m hm ↦ le_antisymm
    ((map_mono (normalClosureSeries_antitone H hm)).trans hn)
    (map_mono (le_normalClosureSeries H m))⟩

variable [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

/-- **Ribes–Zalesskii, Theorem 8.3.2(b) ⇒ (c).** A closed subgroup
whose images are subnormal in all finite quotients is the intersection
of its iterated closed normal closures. -/
theorem iInf_normalClosureSeries_eq_of_subnormal_images (hc : IsClosed (H : Set G))
    (h : ∀ U : OpenNormalSubgroup G, (H.map (quotientProj U).toMonoidHom).IsSubnormal) :
    iInf (normalClosureSeries H) = H := by
  refine le_antisymm (subgroup_le_of_quotient_images hc ?_) (le_iInf (le_normalClosureSeries H))
  intro U
  obtain ⟨n, hn⟩ := exists_normalClosureSeries_map_le (H := H) (quotientProj U) (h U) le_rfl
  exact (map_mono (iInf_le _ n)).trans hn

end ProCGroups.NormalSubgroups
