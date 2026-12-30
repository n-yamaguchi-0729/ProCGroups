/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGroups.HallRestriction
public import Nyll.ProCGroups.Profinite.HallSubgroups

/-!
# Hall subgroups and closed normal subgroups

Taking the intersection with a closed normal subgroup commutes with
all finite quotient projections. This identifies the Hall subgroups
in the induced profinite topology.
-/

@[expose] public section

namespace ProCGroups

open _root_.Subgroup ProC ProC.OpenNormalSubgroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] {σ τ : Set ℕ} {H N : Subgroup G}

/-- Taking the intersection with a closed normal subgroup commutes
with all finite quotient images of a profinite Hall subgroup. -/
theorem IsProfiniteHall.map_inf_normal [hn : N.Normal] (h : IsProfiniteHall σ H)
    (hc : IsClosed (N : Set G)) (U : OpenNormalSubgroup G) :
    (H ⊓ N).map (quotientProj U).toMonoidHom =
      H.map (quotientProj U).toMonoidHom ⊓ N.map (quotientProj U).toMonoidHom := by
  let M (V : OpenNormalSubgroup G) :=
    H.map (quotientProj V).toMonoidHom ⊓ N.map (quotientProj V).toMonoidHom
  have hm {V W : OpenNormalSubgroup G} (hle : V ≤ W) :
      (M V).map (transition (U := V) (V := W) hle).toMonoidHom = M W := by
    have := hn.map (quotientProj V).toMonoidHom (quotientProj_surjective V)
    unfold M
    rw [((isProfiniteHall_iff h.isClosed).mp h V).map_inf_normal _ (transition_surjective hle),
      map_map, map_map]
    rfl
  obtain ⟨L, _, he⟩ := exists_closed_subgroup_of_finite_images
    (G := G) (fun V K ↦ K = M V) (fun _ ↦ ⟨_, rfl⟩) (by
      intro V W hle K hk
      exact (congrArg (Subgroup.map _) hk).trans (hm hle))
  have hl : L ≤ H ⊓ N := le_inf
    (subgroup_le_of_quotient_images h.isClosed fun V ↦ (he V).trans_le inf_le_left)
    (subgroup_le_of_quotient_images hc fun V ↦ (he V).trans_le inf_le_right)
  exact le_antisymm (le_inf (map_mono inf_le_left) (map_mono inf_le_right))
    ((he U).symm.trans_le (map_mono hl))

variable [T2Space G]

/-- Restrict a Hall subgroup to a closed normal subgroup. -/
theorem IsProfiniteHall.restrict_normal [hn : N.Normal] (h : IsProfiniteHall σ H)
    (hc : IsClosed (N : Set G)) :
    letI : CompactSpace N := isCompact_iff_compactSpace.mp hc.isCompact
    IsProfiniteHall σ (H.subgroupOf N) := by
  have : CompactSpace N := isCompact_iff_compactSpace.mp hc.isCompact
  apply (isProfiniteHall_iff (h.isClosed.preimage (continuous_subtypeVal :
    Continuous (Subtype.val : N → G)))).mpr
  intro V
  obtain ⟨U, f, hf, he⟩ := exists_ambient_quotient_factor hc V
  have := hn.map (quotientProj U).toMonoidHom (quotientProj_surjective U)
  rw [← he, ← map_map, ← inf_subgroupOf_right H N,
    map_subgroupOf_subgroupMap _ inf_le_right, h.map_inf_normal hc,
    inf_subgroupOf_right]
  exact ((isProfiniteHall_iff h.isClosed).mp h U).restrict_normal.map f hf

/-- Transitivity for nested sets of primes. In particular a Sylow subgroup
of a Hall subgroup is Sylow in the ambient group for primes in its support. -/
theorem IsProfiniteHall.trans (h : IsProfiniteHall σ N) [CompactSpace N]
    {T : Subgroup N} (k : IsProfiniteHall τ T) (hd : τ ⊆ σ) :
    IsProfiniteHall τ (T.map N.subtype) := by
  apply (isProfiniteHall_iff (k.isClosed.isCompact.image continuous_subtypeVal).isClosed).mpr
  intro U
  let q := quotientProj U
  let f : N →ₜ* N.map q.toMonoidHom := ⟨q.toMonoidHom.subgroupMap N,
    (q.continuous.comp continuous_subtypeVal).subtype_mk _⟩
  have hm := k.finite_image f (MonoidHom.subgroupMap_surjective _ _)
  have ht : T.map N.subtype ≤ N := map_subtype_le T
  apply ((isProfiniteHall_iff h.isClosed).mp h U).trans (map_mono ht) _ hd
  rw [← map_subgroupOf_subgroupMap _ ht, map_subtype_inj.mp (map_subgroupOf_eq_of_le ht)]
  exact hm

end ProCGroups
