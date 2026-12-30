/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGroups.FrobeniusKernel
public import Nyll.ProCGroups.Profinite.IsolatedQuotients
public import Nyll.ProCGroups.Profinite.NormalHall

/-!
# Normal complements to isolated Hall subgroups

In each finite quotient the image is either the whole quotient or an
isolated Hall subgroup. Frobenius' theorem provides a normal Hall
subgroup for the complementary set of primes in both cases.
-/

@[expose] public section

namespace ProCGroups

open _root_.Subgroup ProC FiniteGroupClass ProC.OpenNormalSubgroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  {H N K : Subgroup G} {σ : Set ℕ}

/-- A closed normal subgroup disjoint from a Hall subgroup has
prime support in the complementary set. -/
theorem IsProfiniteHall.proSigma_of_disjoint_normal [N.Normal]
    (hh : IsProfiniteHall σ H) (hn : IsClosed (N : Set G)) (hd : Disjoint N H) :
    HasOpenNormalBasisInClass (sigmaGroup σᶜ) N := by
  have : CompactSpace N := isCompact_iff_compactSpace.mp hn.isCompact
  have hm : IsProfiniteHall σ (H.subgroupOf N) := hh.restrict_normal hn
  have he : H.subgroupOf N = ⊥ := bot_unique fun x hx ↦
    Subtype.ext (disjoint_def.mp hd x.property hx)
  rw [he] at hm
  intro W ho h1
  obtain ⟨U, hu⟩ := ProC.exists_openNormalSubgroup_sub_open_nhds_of_one ho h1
  refine ⟨U, hu, inferInstance, ?_⟩
  simpa only [Subgroup.map_bot, index_bot] using hm.index U

/-- A normal Hall complement contains any closed normal subgroup
disjoint from the original Hall subgroup, and equals it if the latter
is itself a complement. -/
theorem IsProfiniteHall.eq_normal_complement [K.Normal] [N.Normal]
    (hh : IsProfiniteHall σ H) (hk : IsProfiniteHall σᶜ K)
    (hn : IsClosed (N : Set G)) (hc : N.IsComplement' H) : N = K := by
  have hle := hk.le_of_normal (hh.proSigma_of_disjoint_normal hn hc.disjoint)
  apply le_antisymm hle
  intro x hx
  obtain ⟨a, ha, b, hb, he⟩ := mem_sup_of_normal_left.mp
    (show x ∈ N ⊔ H from hc.sup_eq_top.symm ▸ mem_top x)
  have hb' : b ∈ K := (K.mul_mem_cancel_left (hle ha)).mp (he.symm ▸ hx)
  rw [disjoint_def.mp (hh.isComplement hk).disjoint hb hb', mul_one] at he
  exact he ▸ ha

namespace IsIsolatedSubgroup

/-- A normal Hall subgroup complementary to an isolated Hall subgroup
of a profinite group exists. -/
theorem exists_normal_hall (h : IsIsolatedSubgroup H) (hh : IsProfiniteHall σ H) :
    ∃ K : Subgroup G, K.Normal ∧ IsProfiniteHall σᶜ K := by
  apply exists_normal_profiniteHall_iff.mpr
  intro U
  let B := H.map (quotientProj U).toMonoidHom
  have hb : IsFiniteHall σ B := (isProfiniteHall_iff hh.isClosed).mp hh U
  by_cases ht : B = ⊤
  · refine ⟨⊥, inferInstance, hb.complement ?_⟩
    rw [ht]
    exact isComplement'_of_card_mul_and_disjoint
      (by rw [card_top, card_bot, mul_one]) disjoint_bot_right
  have hi := h.map_of_ne_top hh (quotientProj U) (quotientProj_surjective U) ht
  exact ⟨hi.kernel, inferInstance, hb.complement hi.kernel_isComplement.symm⟩

/-- **Ribes–Zalesskii, Lemma 4.6.5(a).** An isolated Hall subgroup of a
profinite group admits exactly one closed normal complement. -/
theorem existsUnique_normal_complement (h : IsIsolatedSubgroup H) (hh : IsProfiniteHall σ H) :
    ∃! K : Subgroup G, K.Normal ∧ IsClosed (K : Set G) ∧ K.IsComplement' H := by
  obtain ⟨K, hn, hk⟩ := h.exists_normal_hall hh
  refine ⟨K, ⟨hn, hk.isClosed, (hh.isComplement hk).symm⟩, ?_⟩
  rintro N ⟨hN, hc, he⟩
  exact hh.eq_normal_complement hk hc he

end IsIsolatedSubgroup

end ProCGroups
