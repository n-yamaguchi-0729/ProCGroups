/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Profinite.Frobenius

/-!
# Fixed points of a complement on finite quotients

Identify `K / (K ∩ U)` with the image of `K` in `G / U`. We keep the
acting element in the original complement, so the criterion still tests
nonidentity elements of the complement that die in a finite quotient.
-/

@[expose] public section

namespace ProCGroups

open _root_.Subgroup ProC.OpenNormalSubgroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  {K H : Subgroup G} [K.Normal] {σ : Set ℕ}

/-- The image of the complement is proper precisely when the quotient
does not kill the normal Hall subgroup. -/
theorem IsProfiniteHall.map_complement_ne_top_iff (hk : IsProfiniteHall σ K)
    (hh : IsClosed (H : Set G)) (hc : K.IsComplement' H) (U : OpenNormalSubgroup G) :
    H.map (quotientProj U).toMonoidHom ≠ ⊤ ↔ ¬ K ≤ (U : Subgroup G) := by
  have h := hk.complement_image hh hc U
  have he : H.map (quotientProj U).toMonoidHom = ⊤ ↔
      K.map (quotientProj U).toMonoidHom = ⊥ :=
    ⟨fun ht ↦ isComplement'_top_right.mp (ht ▸ h),
      fun hb ↦ isComplement'_bot_left.mp (hb ▸ h)⟩
  rw [Ne, he, K.map_eq_bot_iff, quotientProj_toMonoidHom, QuotientGroup.ker_mk']

/-- **Ribes–Zalesskii, Lemma 4.6.7.** A closed complement of a normal
Hall subgroup acts fixed-point-freely if and only if it acts
fixed-point-freely on every finite quotient of the form `K / (K ∩ U)`. -/
theorem isFixedPointFreeOn_iff_quotient (hk : IsProfiniteHall σ K)
    (hh : IsClosed (H : Set G)) (hc : K.IsComplement' H) :
    IsFixedPointFreeOn H K ↔ ∀ (U : OpenNormalSubgroup G) (a : G),
      a ∈ H → a ≠ 1 → ∀ k ∈ K,
        Commute (quotientProj U a) (quotientProj U k) → quotientProj U k = 1 := by
  constructor
  · intro hf U a ha hn k hm he
    by_contra hne
    have ht : ¬ K ≤ (U : Subgroup G) :=
      fun h ↦ hne (quotientProj_eq_one_iff.mpr (h hm))
    have hp := (hk.map_complement_ne_top_iff hh hc U).mpr ht
    have hb : H ≠ ⊥ := fun h ↦ hn (mem_bot.mp (h ▸ ha))
    have hu : H ≠ ⊤ := by
      rintro rfl
      exact ht ((isComplement'_top_right.mp hc).le.trans bot_le)
    have hi := (isIsolatedSubgroup_iff_fixedPointFree hb hu hc).mpr hf
    have hh' := (hk.isComplement_iff hh).mp hc
    have hi' := hi.map_of_ne_top hh' _ (quotientProj_surjective U) hp
    have hi'' := hi.injective_of_map_ne_top hh' _ (quotientProj_surjective U) hp
    have hn' : quotientProj U a ≠ 1 := fun ha' ↦ hn (congrArg Subtype.val
      (hi'' (a₁ := ⟨a, ha⟩) (a₂ := 1) (ha'.trans (map_one _).symm)))
    exact hne (hi'.fixedPointFree (hk.complement_image hh hc U).disjoint _
      (mem_map_of_mem _ ha) hn' _ (mem_map_of_mem _ hm) he)
  · intro hf a ha hn k hm he
    exact eq_of_forall_quotientProj_eq fun U ↦
      (hf U a ha hn k hm (he.map (quotientProj U))).trans (map_one _).symm

end ProCGroups
