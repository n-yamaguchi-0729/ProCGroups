/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Order.SupernaturalIndex

/-!
# Finite supernatural index and openness

Finite divisors are detected in a single quotient. When the index itself
is finite, the detecting open overgroup cannot be refined without losing
the original subgroup.
-/

@[expose] public section

namespace ProCGroups

open ProC ProC.OpenNormalSubgroup Supernatural

variable {G : Type*} [Group G] [TopologicalSpace G] {H : Subgroup G}

/-- The ordinary indices of open neighborhoods of a subgroup are directed
under divisibility by passing to intersections. -/
theorem directed_open_indices (H : Subgroup G) :
    Directed (· ≤ ·) (fun U : OpenNormalSubgroup G ↦ ofNat (H ⊔ (U : Subgroup G)).index) := by
  intro U V
  refine ⟨U ⊓ V, ofNat_le_ofNat.mpr (Subgroup.index_dvd_of_le ?_),
    ofNat_le_ofNat.mpr (Subgroup.index_dvd_of_le ?_)⟩
  · exact sup_le_sup_left (show (U : Subgroup G) ⊓ V ≤ U from inf_le_left) H
  · exact sup_le_sup_left (show (U : Subgroup G) ⊓ V ≤ V from inf_le_right) H

/-- A positive integer divides the index precisely when it divides the
index of the image in some finite quotient. -/
theorem ofNat_le_supernaturalIndex_iff {m : ℕ} (hm : m ≠ 0) :
    ofNat m ≤ supernaturalIndex H ↔
      ∃ U : OpenNormalSubgroup G, m ∣ (H.map (quotientProj U).toMonoidHom).index := by
  rw [supernaturalIndex, ofNat_le_iSup_iff (directed_open_indices H) hm]
  exact exists_congr fun U ↦ by rw [index_map_quotientProj, ofNat_le_ofNat]

/-- A positive integer divides the order precisely when it divides the
order of one finite quotient. -/
theorem ofNat_le_supernaturalOrder_iff {m : ℕ} (hm : m ≠ 0) :
    ofNat m ≤ supernaturalOrder G ↔
      ∃ U : OpenNormalSubgroup G, m ∣ Nat.card (G ⧸ (U : Subgroup G)) := by
  rw [supernaturalOrder, ofNat_le_supernaturalIndex_iff hm]
  exact exists_congr fun U ↦ by rw [Subgroup.map_bot, Subgroup.index_bot]

variable [IsTopologicalGroup G] [CompactSpace G]

/-- Passing to the topological closure does not change the index. -/
theorem supernaturalIndex_topologicalClosure (H : Subgroup G) :
    supernaturalIndex H.topologicalClosure = supernaturalIndex H := by
  refine le_antisymm (supernaturalIndex_antitone H.le_topologicalClosure) ?_
  rw [supernaturalIndex_eq_iSup_open H]
  refine iSup_le fun K ↦ ofNat_index_le_supernaturalIndex K.property.1 ?_
  exact H.topologicalClosure_minimal K.property.2 (K.val.isClosed_of_isOpen K.property.1)

/-- **Ribes–Zalesskii, Proposition 2.3.2(a).** A closed subgroup of a
profinite group is open exactly when its supernatural index is finite. -/
theorem supernaturalIndex_isFinite_iff [TotallyDisconnectedSpace G] (hc : IsClosed (H : Set G)) :
    (supernaturalIndex H).IsFinite ↔ IsOpen (H : Set G) := by
  constructor
  · intro h
    obtain ⟨U, he⟩ := h.exists_eq_iSup (directed_open_indices H)
    let K := H ⊔ (U : Subgroup G)
    have hk : IsOpen (K : Set G) := Subgroup.isOpen_mono le_sup_right (openNormalSubgroup_isOpen U)
    have : Finite (G ⧸ K) := K.quotient_finite_of_isOpen hk
    have : K.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    suffices hle : K ≤ H from Subgroup.isOpen_mono hle hk
    refine le_trans ?_ (closedSubgroup_eq_sInf_open (⟨H, hc⟩ : ClosedSubgroup G)).ge
    refine le_sInf fun L hL ↦ ?_
    have hopen : IsOpen (↑(K ⊓ L) : Set G) := hk.inter hL.1
    have hdiv : (K ⊓ L).index ∣ K.index :=
      ofNat_le_ofNat.mp ((ofNat_index_le_supernaturalIndex hopen
        (le_inf (show H ≤ K from le_sup_left) hL.2)).trans he.ge)
    exact (Subgroup.eq_of_index_dvd_index inf_le_left hdiv).ge.trans inf_le_right
  · intro ho
    have := H.quotient_finite_of_isOpen ho
    exact ⟨H.index, Subgroup.index_ne_zero_of_finite, (supernaturalIndex_of_isOpen ho).symm⟩

/-- A profinite group has finite supernatural order if and only if it is finite. -/
theorem supernaturalOrder_isFinite_iff [T2Space G] [TotallyDisconnectedSpace G] :
    (supernaturalOrder G).IsFinite ↔ Finite G := by
  constructor
  · intro h
    have hopen := (supernaturalIndex_isFinite_iff
      (H := (⊥ : Subgroup G)) isClosed_singleton).mp h
    have := (⊥ : Subgroup G).quotient_finite_of_isOpen hopen
    exact Finite.of_injective (QuotientGroup.mk' (⊥ : Subgroup G))
      ((MonoidHom.ker_eq_bot_iff _).mp (QuotientGroup.ker_mk' _))
  · intro h
    have : DiscreteTopology G := Finite.instDiscreteTopology
    exact ⟨Nat.card G, Nat.card_pos.ne', (supernaturalOrder_of_discrete G).symm⟩

end ProCGroups
