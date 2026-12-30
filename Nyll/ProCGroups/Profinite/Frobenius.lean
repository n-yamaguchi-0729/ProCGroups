/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Profinite.FrobeniusKernel
public import Nyll.ProCGroups.Profinite.HallQuotients

/-!
# Profinite Frobenius groups

We require a nontrivial proper complement and kernel throughout.
The centralizer and semidirect product criteria refer to the original
profinite group and do not assume that it is infinite.
-/

@[expose] public section

namespace ProCGroups

open _root_.Subgroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G]

/-- A profinite group with a closed isolated Hall subgroup. -/
def IsProfiniteFrobenius (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] : Prop :=
  ∃ (σ : Set ℕ) (H : Subgroup G), IsProfiniteHall σ H ∧ IsIsolatedSubgroup H

variable [T2Space G] [TotallyDisconnectedSpace G]

/-- **Ribes–Zalesskii, Theorem 4.6.9(a,b).** The complement can be taken finite. -/
theorem isProfiniteFrobenius_iff_finite :
    IsProfiniteFrobenius G ↔ ∃ (σ : Set ℕ) (H : Subgroup G),
      IsProfiniteHall σ H ∧ IsIsolatedSubgroup H ∧ Finite H := by
  exact ⟨fun ⟨σ, H, hh, hi⟩ ↦ ⟨σ, H, hh, hi, hi.finite_of_hall hh⟩,
    fun ⟨σ, H, hh, hi, _⟩ ↦ ⟨σ, H, hh, hi⟩⟩

/-- **Ribes–Zalesskii, Theorem 4.6.9(a,d).** The semidirect product
criterion with coprime kernel and complement. -/
theorem isProfiniteFrobenius_iff_fixedPointFree :
    IsProfiniteFrobenius G ↔ ∃ (σ : Set ℕ) (K H : Subgroup G),
      K.Normal ∧ IsProfiniteHall σ K ∧ IsClosed (H : Set G) ∧ K.IsComplement' H ∧
      H ≠ ⊥ ∧ H ≠ ⊤ ∧ IsFixedPointFreeOn H K := by
  constructor
  · rintro ⟨σ, H, hh, hi⟩
    obtain ⟨K, hn, hk⟩ := hi.exists_normal_hall hh
    have hc := (hh.isComplement hk).symm
    exact ⟨σᶜ, K, H, hn, hk, hh.isClosed, hc, hi.ne_bot, hi.ne_top,
      hi.fixedPointFree hc.disjoint⟩
  · rintro ⟨σ, K, H, hn, hk, hh, hc, hb, ht, hf⟩
    exact ⟨σᶜ, H, (hk.isComplement_iff hh).mp hc,
      (isIsolatedSubgroup_iff_fixedPointFree hb ht hc).mpr hf⟩

/-- **Ribes–Zalesskii, Theorem 4.6.9(a,e).** A proper nontrivial normal
Hall subgroup is a Frobenius kernel if its nonidentity elements have
centralizers contained in that subgroup. -/
theorem isProfiniteFrobenius_iff_centralizer :
    IsProfiniteFrobenius G ↔ ∃ (σ : Set ℕ) (K : Subgroup G),
      K.Normal ∧ IsProfiniteHall σ K ∧ K ≠ ⊥ ∧ K ≠ ⊤ ∧
      ∀ k ∈ K, k ≠ 1 → centralizer ({k} : Set G) ≤ K := by
  constructor
  · rintro ⟨σ, H, hh, hi⟩
    obtain ⟨K, hn, hk⟩ := hi.exists_normal_hall hh
    have hc := hh.isComplement hk
    refine ⟨σᶜ, K, hn, hk, ?_, ?_, fun _ ha hne ↦ hi.centralizer_le_normal_hall hh hk ha hne⟩
    · rintro rfl
      exact hi.ne_top (isComplement'_bot_right.mp hc)
    · rintro rfl
      exact hi.ne_bot (isComplement'_top_right.mp hc)
  · rintro ⟨σ, K, hn, hk, hb, ht, hz⟩
    obtain ⟨H, hh, hc⟩ := hk.exists_complement
    refine isProfiniteFrobenius_iff_fixedPointFree.mpr
      ⟨σ, K, H, hn, hk, hh.isClosed, hc, ?_, ?_, ?_⟩
    · rintro rfl
      exact ht (isComplement'_bot_right.mp hc)
    · rintro rfl
      exact hb (isComplement'_top_right.mp hc)
    intro a ha hne k hK he
    by_contra hnk
    have ha' : a ∈ centralizer ({k} : Set G) := by
      apply mem_centralizer_iff.mpr
      rintro _ rfl
      exact he.symm
    exact hne (disjoint_def.mp hc.disjoint (hz _ hK hnk ha') ha)

end ProCGroups
