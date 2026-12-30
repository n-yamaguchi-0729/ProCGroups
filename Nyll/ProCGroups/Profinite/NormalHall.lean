/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Profinite.HallTransfer
public import Nyll.ProCGroups.FiniteGroups.NormalHall

/-!
# Normal Hall subgroups of profinite groups

Normality is detected in finite quotients, and the existence of a
normal Hall subgroup passes from those quotients to the profinite group.
-/

@[expose] public section

namespace ProCGroups

open ProC ProC.OpenNormalSubgroup FiniteGroupClass

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] {σ : Set ℕ} {H K : Subgroup G}

/-- A closed subgroup is normal exactly when its images in all finite
continuous quotients are normal. -/
theorem normal_iff_quotient_images (hc : IsClosed (K : Set G)) :
    K.Normal ↔ ∀ U : OpenNormalSubgroup G, (K.map (quotientProj U).toMonoidHom).Normal := by
  refine ⟨fun hk U ↦ hk.map _ (quotientProj_surjective _), fun h ↦ ?_⟩
  constructor
  intro a ha b
  apply (mem_closed_iff_forall_openNormal_quotient hc).mpr
  intro U
  change quotientProj U (b * a * b⁻¹) ∈ K.map (quotientProj U).toMonoidHom
  rw [map_mul, map_mul, map_inv]
  exact (h U).conj_mem _ (Subgroup.mem_map_of_mem _ ha) _

/-- A normal Hall subgroup contains every pro-σ subgroup. -/
theorem IsProfiniteHall.le_of_normal [K.Normal] (hk : IsProfiniteHall σ K)
    (hh : HasOpenNormalBasisInClass (sigmaGroup σ) H) : H ≤ K := by
  apply subgroup_le_of_quotient_images hk.isClosed
  intro U
  have := Subgroup.Normal.map (inferInstance : K.Normal) (quotientProj U).toMonoidHom
    (quotientProj_surjective U)
  exact ((isProfiniteHall_iff hk.isClosed).mp hk U).le_of_normal
    (isSigmaNumber_of_proSigma hh (quotientProj U) (quotientProj_surjective U))

/-- A normal Hall subgroup exists exactly when the same is true
in every finite quotient. -/
theorem exists_normal_profiniteHall_iff :
    (∃ K : Subgroup G, K.Normal ∧ IsProfiniteHall σ K) ↔
      ∀ U : OpenNormalSubgroup G, ∃ B : Subgroup (G ⧸ (U : Subgroup G)),
        B.Normal ∧ IsFiniteHall σ B := by
  constructor
  · rintro ⟨K, hn, hk⟩ U
    exact ⟨_, (normal_iff_quotient_images hk.isClosed).mp hn U,
      (isProfiniteHall_iff hk.isClosed).mp hk U⟩
  · intro h
    let P (U : OpenNormalSubgroup G) (B : Subgroup (G ⧸ (U : Subgroup G))) :=
      B.Normal ∧ IsFiniteHall σ B
    obtain ⟨K, hc, hk⟩ := exists_closed_subgroup_of_finite_images P h (by
      intro U V hu B hb
      exact ⟨hb.1.map _ (transition_surjective hu), hb.2.map _ (transition_surjective hu)⟩)
    exact ⟨K, (normal_iff_quotient_images hc).mpr fun U ↦ (hk U).1,
      (isProfiniteHall_iff hc).mpr fun U ↦ (hk U).2⟩

end ProCGroups
