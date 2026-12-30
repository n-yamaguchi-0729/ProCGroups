/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Order.SupernaturalLimits
public import Nyll.ProCGroups.ProC.OpenNormalSubgroups.Basic
public import Nyll.ProCGroups.ProC.OpenNormalSubgroups.Separation

/-!
# Supernatural indices and orders of profinite groups

The index is the lcm of the indices of the images in all finite quotients.
One may equivalently take all open overgroups or restrict to a cofinal
family of open normal subgroups. In particular the order is independent
of any chosen presentation.
-/

@[expose] public section

noncomputable section

namespace ProCGroups

open ProC ProC.OpenNormalSubgroup Supernatural

variable {G : Type*} [Group G] [TopologicalSpace G] {H K : Subgroup G}

/-- The supernatural index of a subgroup, in prime exponent coordinates.
For a nonclosed subgroup this computes the index of its closure. -/
def supernaturalIndex (H : Subgroup G) : Supernatural :=
  ⨆ U : OpenNormalSubgroup G, ofNat (H ⊔ (U : Subgroup G)).index

/-- The supernatural order of a profinite group is the index of the
trivial subgroup. -/
def supernaturalOrder (G : Type*) [Group G] [TopologicalSpace G] : Supernatural :=
  supernaturalIndex (⊥ : Subgroup G)

/-- The index in the quotient is the index of the corresponding open overgroup. -/
theorem index_map_quotientProj (H : Subgroup G) (U : OpenNormalSubgroup G) :
    (H.map (quotientProj U).toMonoidHom).index = (H ⊔ (U : Subgroup G)).index := by
  rw [← Subgroup.index_comap_of_surjective _ (quotientProj_surjective U),
    Subgroup.comap_map_eq, quotientProj_toMonoidHom, QuotientGroup.ker_mk']

/-- The definition by indices of images in finite quotients from
Ribes–Zalesskii, §2.3. -/
theorem supernaturalIndex_eq_iSup_map (H : Subgroup G) :
    supernaturalIndex H = ⨆ U : OpenNormalSubgroup G,
      ofNat (H.map (quotientProj U).toMonoidHom).index :=
  iSup_congr fun U ↦ congrArg ofNat (index_map_quotientProj H U).symm

/-- The order of a profinite group is the lcm of all its finite quotient orders. -/
theorem supernaturalOrder_eq_iSup (G : Type*) [Group G] [TopologicalSpace G] :
    supernaturalOrder G =
      ⨆ U : OpenNormalSubgroup G, ofNat (Nat.card (G ⧸ (U : Subgroup G))) := by
  apply iSup_congr
  intro U
  rw [bot_sup_eq, Subgroup.index_eq_card]

/-- Indices decrease in divisibility order as the subgroup increases. -/
theorem supernaturalIndex_antitone (h : H ≤ K) : supernaturalIndex K ≤ supernaturalIndex H :=
  iSup_mono fun _ ↦ ofNat_le_ofNat.mpr (Subgroup.index_dvd_of_le (sup_le_sup_right h _))

/-- The index of every subgroup divides the order of its ambient group. -/
theorem supernaturalIndex_le_order (H : Subgroup G) : supernaturalIndex H ≤ supernaturalOrder G :=
  supernaturalIndex_antitone bot_le

/-- **Ribes–Zalesskii, Proposition 2.3.2(c).** It suffices to use any
cofinal family of open normal subgroups. -/
theorem supernaturalIndex_eq_iSup_of_cofinal {ι : Type*} (H : Subgroup G)
    (U : ι → OpenNormalSubgroup G) (h : ∀ V : OpenNormalSubgroup G, ∃ i, U i ≤ V) :
    supernaturalIndex H = ⨆ i, ofNat (H.map (quotientProj (U i)).toMonoidHom).index := by
  refine le_antisymm (iSup_le fun V ↦ ?_) ?_
  · obtain ⟨i, hi⟩ := h V
    refine le_iSup_of_le i ?_
    rw [index_map_quotientProj, ofNat_le_ofNat]
    exact Subgroup.index_dvd_of_le (sup_le_sup_left
      (show (U i : Subgroup G) ≤ V.toOpenSubgroup.toSubgroup from hi) H)
  · rw [supernaturalIndex_eq_iSup_map]
    exact iSup_le fun i ↦ le_iSup_of_le (U i) le_rfl

/-- A finite discrete group has its usual order. -/
theorem supernaturalOrder_of_discrete (G : Type*) [Group G] [TopologicalSpace G]
    [DiscreteTopology G] : supernaturalOrder G = ofNat (Nat.card G) := by
  let U : OpenNormalSubgroup G := ⟨⟨⊥, isOpen_discrete _⟩, inferInstanceAs
    (⊥ : Subgroup G).Normal⟩
  rw [supernaturalOrder_eq_iSup]
  refine le_antisymm (iSup_le fun V ↦ ?_) (le_iSup_of_le U ?_)
  · exact ofNat_le_ofNat.mpr (V : Subgroup G).index_dvd_card
  · exact (congrArg ofNat (Subgroup.index_bot (G := G))).ge

variable [IsTopologicalGroup G] [CompactSpace G]

/-- The index of any open overgroup divides the supernatural index. -/
theorem ofNat_index_le_supernaturalIndex (hk : IsOpen (K : Set G)) (hle : H ≤ K) :
    ofNat K.index ≤ supernaturalIndex H := by
  let V : OpenSubgroup G := ⟨K, hk⟩
  refine le_iSup_of_le (OpenNormalSubgroup.normalCore V) ?_
  exact ofNat_le_ofNat.mpr (Subgroup.index_dvd_of_le
    (sup_le hle (OpenNormalSubgroup.normalCore_le V)))

/-- On open subgroups the supernatural index agrees with the usual index. -/
theorem supernaturalIndex_of_isOpen (h : IsOpen (H : Set G)) :
    supernaturalIndex H = ofNat H.index :=
  le_antisymm (iSup_le fun _ ↦ ofNat_le_ofNat.mpr (Subgroup.index_dvd_of_le le_sup_left))
    (ofNat_index_le_supernaturalIndex h le_rfl)

/-- **Ribes–Zalesskii, Proposition 2.3.2(b).** The index is the lcm of the
ordinary indices of open overgroups, with no normality restriction. -/
theorem supernaturalIndex_eq_iSup_open (H : Subgroup G) :
    supernaturalIndex H = ⨆ K : {K : Subgroup G // IsOpen (K : Set G) ∧ H ≤ K},
      ofNat K.val.index := by
  refine le_antisymm (iSup_le fun U ↦ ?_) (iSup_le fun K ↦
    ofNat_index_le_supernaturalIndex K.property.1 K.property.2)
  refine le_iSup_of_le ⟨H ⊔ (U : Subgroup G),
    Subgroup.isOpen_mono le_sup_right (openNormalSubgroup_isOpen U), le_sup_left⟩ le_rfl

end ProCGroups
