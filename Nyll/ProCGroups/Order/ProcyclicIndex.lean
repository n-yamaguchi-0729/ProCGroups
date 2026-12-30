/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Nyll.ProCGroups.Order.Procyclic
public import Nyll.ProCGroups.Order.FiniteIndex

/-!
# Comparing subgroups of a procyclic profinite group

A closed subgroup of a procyclic group is determined by its supernatural
index. In fact the divisibility relation on indices recovers the entire
inclusion relation. We also construct the open subgroup corresponding to
each finite divisor of the order.
-/

@[expose] public section

namespace ProCGroups.ProC.HasCyclicOpenNormalBasis

open ProCGroups.ProC.OpenNormalSubgroup Supernatural

variable {G : Type*} [Group G] [TopologicalSpace G] {H K : Subgroup G}

/-- For open subgroups it suffices to compare ordinary indices in one
common finite cyclic quotient. -/
theorem open_le_iff_index_dvd (hG : HasCyclicOpenNormalBasis G)
    (hH : IsOpen (H : Set G)) (hK : IsOpen (K : Set G)) :
    H ≤ K ↔ K.index ∣ H.index := by
  refine ⟨Subgroup.index_dvd_of_le, fun hd ↦ ?_⟩
  obtain ⟨U, hu, _, hc⟩ := hG _ (hH.inter hK) ⟨H.one_mem, K.one_mem⟩
  let f := QuotientGroup.mk' (U : Subgroup G)
  have hs : Function.Surjective f := QuotientGroup.mk'_surjective _
  have hker : f.ker ≤ H ⊓ K := by
    rw [QuotientGroup.ker_mk']
    exact hu
  have h₁ := hker.trans inf_le_left
  have h₂ := hker.trans inf_le_right
  have hle : H.map f ≤ K.map f := by
    rw [IsCyclic.subgroup_le_iff_index_dvd, K.index_map_eq hs h₂, H.index_map_eq hs h₁]
    exact hd
  rwa [Subgroup.map_le_iff_le_comap, Subgroup.comap_map_eq_self h₂] at hle

variable [IsTopologicalGroup G]

/-- Each positive integer dividing the order of a procyclic group is the
index of an open subgroup. -/
theorem exists_open_index (hG : HasCyclicOpenNormalBasis G) {m : ℕ} (hm : m ≠ 0)
    (hd : ofNat m ≤ supernaturalOrder G) :
    ∃ H : Subgroup G, IsOpen (H : Set G) ∧ H.index = m := by
  obtain ⟨U, hu⟩ := (ofNat_le_supernaturalOrder_iff hm).mp hd
  obtain ⟨g, hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (hG.quotient_isCyclic U)
  let f := QuotientGroup.mk' (U : Subgroup G)
  let V := Subgroup.zpowers (g ^ (m : ℤ))
  refine ⟨V.comap f, ?_, ?_⟩
  · rw [Subgroup.coe_comap]
    exact (isOpen_discrete _).preimage (show Continuous f from (quotientProj U).continuous_toFun)
  · refine (V.index_comap_of_surjective (f := f) (QuotientGroup.mk'_surjective _)).trans ?_
    rw [Subgroup.index_zpowers_zpow hg, Int.gcd_natCast_natCast,
      orderOf_eq_card_of_zpowers_eq_top hg, Nat.gcd_eq_left hu]

variable [CompactSpace G] [TotallyDisconnectedSpace G]

/-- A subgroup lies in a closed subgroup if and only if the latter's
supernatural index divides the former's. -/
theorem le_iff_supernaturalIndex_le (hG : HasCyclicOpenNormalBasis G)
    (hK : IsClosed (K : Set G)) :
    H ≤ K ↔ supernaturalIndex K ≤ supernaturalIndex H := by
  refine ⟨supernaturalIndex_antitone, fun h ↦ ?_⟩
  refine le_trans ?_ (closedSubgroup_eq_sInf_open (⟨K, hK⟩ : ClosedSubgroup G)).ge
  refine le_sInf fun L hL ↦ ?_
  have := L.quotient_finite_of_isOpen hL.1
  have hdiv := (ofNat_index_le_supernaturalIndex hL.1 hL.2).trans h
  obtain ⟨U, hu⟩ := (ofNat_le_supernaturalIndex_iff Subgroup.index_ne_zero_of_finite).mp hdiv
  rw [index_map_quotientProj] at hu
  have ho : IsOpen (↑(H ⊔ (U : Subgroup G)) : Set G) :=
    Subgroup.isOpen_mono le_sup_right (openNormalSubgroup_isOpen U)
  exact le_sup_left.trans ((hG.open_le_iff_index_dvd ho hL.1).mpr hu)

/-- Closed subgroups of a procyclic group coincide precisely when they
have the same supernatural index. -/
theorem eq_iff_supernaturalIndex_eq (hG : HasCyclicOpenNormalBasis G)
    (hH : IsClosed (H : Set G)) (hK : IsClosed (K : Set G)) :
    H = K ↔ supernaturalIndex H = supernaturalIndex K := by
  rw [le_antisymm_iff, hG.le_iff_supernaturalIndex_le hK,
    hG.le_iff_supernaturalIndex_le hH, and_comm, le_antisymm_iff]

end ProCGroups.ProC.HasCyclicOpenNormalBasis
