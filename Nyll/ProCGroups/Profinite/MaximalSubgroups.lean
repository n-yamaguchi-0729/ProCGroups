/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Frattini
public import Nyll.ProCGroups.Profinite.Frattini

/-!
# Maximal closed subgroups

Maximal closed subgroups are open, and their normal cores reduce their
study to maximal subgroups of finite groups without changing the index.
-/

@[expose] public section

namespace ProCGroups.Frattini

open ClassFieldTower.ProP ProC FiniteGroupClass

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] {M : Subgroup G}

/-- A maximal closed subgroup of a profinite group is open and abstractly
maximal. The converse is valid as well. -/
theorem maximal_closed_iff_open_isCoatom [TotallyDisconnectedSpace G] :
    Subgroup.IsMaximalWithProperty (fun H : Subgroup G ↦ IsClosed (H : Set G)) M ↔
      IsOpen (M : Set G) ∧ IsCoatom M := by
  constructor
  · intro h
    have hopen : IsOpen (M : Set G) := by
      by_contra hn
      apply h.2.1
      have he := closedSubgroup_eq_sInf_open (⟨M, h.1⟩ : ClosedSubgroup G)
      refine he.trans (top_unique (le_sInf fun N hN ↦ ?_))
      by_contra hle
      have hnt : N ≠ ⊤ := fun heq ↦ hle heq.ge
      exact hn ((h.2.2 N hN.2 (N.isClosed_of_isOpen hN.1) hnt) ▸ hN.1)
    refine ⟨hopen, h.2.1, fun N hMN ↦ ?_⟩
    by_contra hn
    exact hMN.ne' (h.2.2 _ hMN.le (N.isClosed_of_isOpen
      (Subgroup.isOpen_mono hMN.le hopen)) hn)
  · rintro ⟨ho, hm⟩
    exact ⟨M.isClosed_of_isOpen ho, hm.1, fun N h _ hn ↦
      le_antisymm (by_contra fun hle ↦ hn (hm.2 N (lt_of_le_not_ge h hle))) h⟩

/-- The finite quotient attached to an open maximal subgroup by its
normal core preserves maximality and index. -/
theorem exists_maximal_finite_quotient (ho : IsOpen (M : Set G)) (hm : IsCoatom M) :
    ∃ U : OpenNormalSubgroup G, (U : Subgroup G) ≤ M ∧
      IsCoatom (M.map (QuotientGroup.mk' (U : Subgroup G))) ∧
      (M.map (QuotientGroup.mk' (U : Subgroup G))).index = M.index := by
  let U := OpenNormalSubgroup.normalCore (⟨M, ho⟩ : OpenSubgroup G)
  have hU : (U : Subgroup G) ≤ M := OpenNormalSubgroup.normalCore_le ⟨M, ho⟩
  have hk : (QuotientGroup.mk' (U : Subgroup G)).ker ≤ M := by
    rw [QuotientGroup.ker_mk']
    exact hU
  exact ⟨U, hU, isCoatom_map_of_ker_le (QuotientGroup.mk'_surjective _) hm hk,
    M.index_map_eq (QuotientGroup.mk'_surjective _) hk⟩

/-- A maximal open subgroup in a pro-`p` group is normal of index `p`. -/
theorem normal_index_of_open_isCoatom {p : ℕ} [Fact p.Prime]
    (hG : HasPGroupOpenNormalBasis p G) (ho : IsOpen (M : Set G)) (hm : IsCoatom M) :
    M.Normal ∧ M.index = p := by
  obtain ⟨U, hU, hm', he⟩ := exists_maximal_finite_quotient ho hm
  have hQ := HasOpenNormalBasisInClass.quotient_mem (pGroup_formation p) hG U
  have := isCoatom_normal_of_isPGroup hQ.2 hm'
  refine ⟨?_, he.symm.trans (card_quotient_eq_prime_of_isCoatom_isPGroup hQ.2 hm')⟩
  have hk : (QuotientGroup.mk' (U : Subgroup G)).ker ≤ M := by
    rw [QuotientGroup.ker_mk']
    exact hU
  rw [← Subgroup.comap_map_eq_self hk]
  exact Subgroup.normal_comap _

/-- **Ribes–Zalesskii, Lemma 2.8.7(a).** Maximal closed subgroups of a
pro-`p` group are normal of index `p`. -/
theorem normal_index_of_maximal_closed [TotallyDisconnectedSpace G] {p : ℕ} [Fact p.Prime]
    (hG : HasPGroupOpenNormalBasis p G)
    (hM : Subgroup.IsMaximalWithProperty (fun H : Subgroup G ↦ IsClosed (H : Set G)) M) :
    M.Normal ∧ M.index = p := by
  obtain ⟨ho, hm⟩ := maximal_closed_iff_open_isCoatom.mp hM
  exact normal_index_of_open_isCoatom hG ho hm

end ProCGroups.Frattini
