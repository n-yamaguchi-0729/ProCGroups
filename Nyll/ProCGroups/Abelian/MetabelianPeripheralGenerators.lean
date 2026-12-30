/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.MetabelianCommutatorDisplacements
public import Mathlib.Topology.Algebra.Group.ClosedSubgroup

/-! # A generating pair with a prescribed peripheral commutator -/

public section

noncomputable section

namespace ProCGroups.Abelian

open ProCGroups.Completion ProCGroups.Generation
open scoped IsMulCommutative commutatorElement

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

local notation "D" => Subgroup.closedCommutator G

omit [CompactSpace G] [TotallyDisconnectedSpace G] in
private theorem isMulCommutative_of_pairwise_commuting_generators {s : Set G}
    (hs : TopologicallyGenerates s) (hc : ∀ x ∈ s, ∀ y ∈ s, Commute x y) :
    IsMulCommutative G := by
  apply isMulCommutative_iff.mpr
  intro g h
  apply commute_of_topologicallyGenerates hs h _ g
  intro x hx
  exact (commute_of_topologicallyGenerates hs x (fun y hy => hc y hy x hx) h).symm

omit [CompactSpace G] [TotallyDisconnectedSpace G] in
private theorem isClosed_center : IsClosed (Subgroup.center G : Set G) := by
  rw [← Subgroup.centralizer_univ]
  exact Set.isClosed_centralizer _

omit [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- If two elements and central elements generate the group, their
commutator generates the whole closed commutator subgroup. -/
theorem closedCommutator_eq_closure_zpowers_of_pair_and_center (x y : G)
    (hcen : ⁅x, y⁆ ∈ Subgroup.center G)
    (hgen : TopologicallyGenerates (({x, y} : Set G) ∪ (Subgroup.center G : Set G))) :
    D = (Subgroup.zpowers ⁅x, y⁆).topologicalClosure := by
  let C := (Subgroup.zpowers ⁅x, y⁆).topologicalClosure
  have hC : C ≤ Subgroup.center G := Subgroup.topologicalClosure_minimal _
    (Subgroup.zpowers_le.mpr hcen) isClosed_center
  let : C.Normal := Subgroup.normal_of_le_center hC
  let : IsClosed (C : Set G) := Subgroup.isClosed_topologicalClosure _
  let : T2Space (G ⧸ C) := QuotientGroup.instT2Space (H := C)
  let q := ContinuousMonoidHom.quotientMk C
  have hc : ⁅q x, q y⁆ = 1 := by
    change ⁅q.toMonoidHom x, q.toMonoidHom y⁆ = 1
    rw [← map_commutatorElement q.toMonoidHom]
    exact (QuotientGroup.eq_one_iff (N := C) _).mpr
      (Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _))
  have hq := topologicallyGenerates_image_of_continuousMonoidHom_surjective q
    (QuotientGroup.mk'_surjective C) hgen
  have hcq {z : G} (hz : z ∈ Subgroup.center G) (g : G) : Commute (q g) (q z) :=
    (show Commute g z from Subgroup.mem_center_iff.mp hz g).map q.toMonoidHom
  have : IsMulCommutative (G ⧸ C) := by
    apply isMulCommutative_of_pairwise_commuting_generators hq
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    rcases ha with ha | ha
    · rcases hb with hb | hb
      · rcases Set.mem_insert_iff.mp ha with rfl | ha
        · rcases Set.mem_insert_iff.mp hb with rfl | hb
          · exact Commute.refl _
          · rw [Set.mem_singleton_iff.mp hb]
            exact commutatorElement_eq_one_iff_commute.mp hc
        · rw [Set.mem_singleton_iff.mp ha]
          rcases Set.mem_insert_iff.mp hb with rfl | hb
          · exact (commutatorElement_eq_one_iff_commute.mp hc).symm
          · rw [Set.mem_singleton_iff.mp hb]
      · exact hcq hb a
    · exact (hcq ha b).symm
  apply le_antisymm
  · have hmap : (_root_.commutator G).map q.toMonoidHom = ⊥ :=
      (map_commutator_of_surjective (QuotientGroup.mk'_surjective C)).trans
        ((_root_.commutator_eq_bot_iff (G ⧸ C)).mpr inferInstance)
    have hle : _root_.commutator G ≤ C := by
      have h := (Subgroup.map_eq_bot_iff (f := q.toMonoidHom) (H := _root_.commutator G)).mp hmap
      change _root_.commutator G ≤ (QuotientGroup.mk' C).ker at h
      rw [QuotientGroup.ker_mk'] at h
      exact h
    exact Subgroup.topologicalClosure_minimal _ hle (Subgroup.isClosed_topologicalClosure _)
  · apply Subgroup.topologicalClosure_minimal _ _ (Subgroup.isClosed_closedCommutator G)
    exact Subgroup.zpowers_le.mpr (Subgroup.commutator_le_closedCommutator G
      (Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)))

omit [T2Space G] [TotallyDisconnectedSpace G] in
private theorem map_closed_normalClosure_singleton
    {Q : Type*} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q]
    (q : G →ₜ* Q) (hq : Function.Surjective q) (z : G) :
    ((Subgroup.normalClosure ({z} : Set G)).topologicalClosure).map q.toMonoidHom =
      (Subgroup.normalClosure ({q z} : Set Q)).topologicalClosure := by
  have hmap := Subgroup.map_normalClosure ({z} : Set G) q.toMonoidHom hq
  rw [Set.image_singleton] at hmap
  apply le_antisymm
  · apply Subgroup.map_topologicalClosure_le_of_map_le q.continuous
    · exact hmap.le.trans (Subgroup.le_topologicalClosure _)
    · exact Subgroup.isClosed_topologicalClosure _
  · apply Subgroup.topologicalClosure_minimal _ _
      ((Subgroup.isClosed_topologicalClosure _).isCompact.image q.continuous).isClosed
    change (Subgroup.normalClosure ({q.toMonoidHom z} : Set Q)) ≤ _
    rw [← hmap]
    exact Subgroup.map_mono (Subgroup.le_topologicalClosure _)

omit [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] in
private theorem closed_normalClosure_singleton_eq_zpowers_of_mem_center {z : G}
    (hz : z ∈ Subgroup.center G) :
    (Subgroup.normalClosure ({z} : Set G)).topologicalClosure =
      (Subgroup.zpowers z).topologicalClosure := by
  congr 1
  have hcz : Subgroup.zpowers z ≤ Subgroup.center G := Subgroup.zpowers_le.mpr hz
  let : (Subgroup.zpowers z).Normal := Subgroup.normal_of_le_center hcz
  apply le_antisymm
  · exact Subgroup.normalClosure_le_normal fun t ht =>
      (Set.mem_singleton_iff.mp ht).symm ▸ Subgroup.mem_zpowers z
  · exact Subgroup.zpowers_le.mpr (Subgroup.subset_normalClosure (Set.mem_singleton z))

variable [IsMulCommutative (Subgroup.closedCommutator G)]

omit [TotallyDisconnectedSpace G] in
/-- When the derived subgroup is the closed normal closure of a peripheral
element, its image in the central quotient is generated by either that
element or the basic commutator of a pair of lifts. -/
theorem quotient_pairConjugationDisplacements_zpowers_eq (x y z : G)
    (hgen : TopologicallyGenerates (({x, y} : Set G) ∪ (D : Set G)))
    (hz : D = (Subgroup.normalClosure ({z} : Set G)).topologicalClosure) :
    let q := QuotientGroup.mk' (pairConjugationDisplacements x y)
    (Subgroup.zpowers (q z)).topologicalClosure =
      (Subgroup.zpowers (q ⁅x, y⁆)).topologicalClosure := by
  intro q
  let T := pairConjugationDisplacements x y
  let : IsClosed (T : Set G) := isClosed_pairConjugationDisplacements x y
  let : T2Space (G ⧸ T) := QuotientGroup.instT2Space (H := T)
  let Q := ContinuousMonoidHom.quotientMk T
  have hcenter : (D).map q ≤ Subgroup.center (G ⧸ T) :=
    map_derived_le_center_quotient_pairConjugationDisplacements x y hgen
  have hzD : z ∈ D := hz.symm ▸
    (Subgroup.normalClosure ({z} : Set G)).le_topologicalClosure
      (Subgroup.subset_normalClosure (Set.mem_singleton _))
  have hzq : q z ∈ Subgroup.center (G ⧸ T) := hcenter ⟨z, hzD, rfl⟩
  have hwD : ⁅x, y⁆ ∈ D := Subgroup.commutator_le_closedCommutator G
    (Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y))
  have hwq : ⁅q x, q y⁆ ∈ Subgroup.center (G ⧸ T) := by
    rw [← map_commutatorElement q]
    exact hcenter ⟨_, hwD, rfl⟩
  have h1 : (D).map q = (Subgroup.zpowers (q z)).topologicalClosure := by
    change (D).map Q.toMonoidHom = _
    rw [hz]
    exact (map_closed_normalClosure_singleton Q (QuotientGroup.mk'_surjective T) z).trans
      (closed_normalClosure_singleton_eq_zpowers_of_mem_center (show Q z ∈ _ from hzq))
  have h2 : TopologicallyGenerates (({q x, q y} : Set (G ⧸ T)) ∪
      (Subgroup.center (G ⧸ T) : Set (G ⧸ T))) := by
    apply topologicallyGenerates_mono (topologicallyGenerates_image_of_continuousSurjective q
      continuous_quotient_mk' (QuotientGroup.mk'_surjective T) hgen)
    rw [Set.image_union, Set.image_insert_eq, Set.image_singleton]
    exact Set.union_subset_union le_rfl hcenter
  have h3 : (D).map q ≤ (Subgroup.zpowers (q ⁅x, y⁆)).topologicalClosure := by
    rw [map_commutatorElement q,
      ← closedCommutator_eq_closure_zpowers_of_pair_and_center _ _ hwq h2]
    exact Subgroup.closedCommutator_map_le Q
  apply le_antisymm (h1.symm.trans_le h3)
  exact Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.mpr
    (h1 ▸ (show q ⁅x, y⁆ ∈ (D).map q from ⟨_, hwD, rfl⟩)))
    (Subgroup.isClosed_topologicalClosure _)


omit [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] in
/-- A closed subgroup covering the abelianization and containing a normal
generator of the derived group generates the entire metabelian group. -/
theorem eq_top_of_sup_derived_eq_top_of_mem_normalGenerator (H : Subgroup G)
    (hH : IsClosed (H : Set G)) (hHD : H ⊔ D = ⊤) {z : G} (hzH : z ∈ H)
    (hz : D = (Subgroup.normalClosure ({z} : Set G)).topologicalClosure) : H = ⊤ := by
  have hzD : z ∈ D := hz.symm ▸
    (Subgroup.normalClosure ({z} : Set G)).le_topologicalClosure
      (Subgroup.subset_normalClosure (Set.mem_singleton _))
  have hD : D ≤ H := by
    rw [hz]
    apply Subgroup.topologicalClosure_minimal _ _ hH
    apply (Subgroup.closure_le H).mpr
    intro t ht
    obtain ⟨r, hr, hrz⟩ := Group.mem_conjugatesOfSet_iff.mp ht
    have hr' := Set.mem_singleton_iff.mp hr
    subst r
    obtain ⟨g, rfl⟩ := isConj_iff.mp hrz
    have hg : g ∈ H ⊔ D := hHD.symm ▸ Subgroup.mem_top g
    obtain ⟨a, ha, b, hb, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hg
    have hcomm : Commute b z :=
      congrArg Subtype.val (mul_comm (⟨b, hb⟩ : D) (⟨z, hzD⟩ : D))
    have hfix : b * z * b⁻¹ = z := by rw [hcomm.eq, mul_inv_cancel_right]
    have heq : (a * b) * z * (a * b)⁻¹ = a * z * a⁻¹ := by
      calc
        _ = a * (b * z * b⁻¹) * a⁻¹ := by group
        _ = _ := by rw [hfix]
    rw [heq]
    exact H.mul_mem (H.mul_mem ha hzH) (H.inv_mem ha)
  exact (sup_eq_left.mpr hD).symm.trans hHD

omit [TotallyDisconnectedSpace G] in
private theorem topologicallyGenerates_of_pair_normalGenerator (x y z : G)
    (hgen : TopologicallyGenerates (({x, y} : Set G) ∪ (D : Set G)))
    (hz : D = (Subgroup.normalClosure ({z} : Set G)).topologicalClosure)
    (hw : z ∈ (Subgroup.zpowers ⁅x, y⁆).topologicalClosure) :
    TopologicallyGenerates ({x, y} : Set G) := by
  let H := (Subgroup.closure ({x, y} : Set G)).topologicalClosure
  have hH : IsClosed (H : Set G) := Subgroup.isClosed_topologicalClosure _
  have hHsup : IsClosed ((H ⊔ D : Subgroup G) : Set G) :=
    ProCGroups.Subgroup.isClosed_sup_of_normal _ _ hH (Subgroup.isClosed_closedCommutator G)
  have hs : ({x, y} : Set G) ∪ (D : Set G) ⊆ (H ⊔ D : Subgroup G) := by
    rintro u (hu | hu)
    · exact (le_sup_left : H ≤ H ⊔ D)
        (Subgroup.le_topologicalClosure _ (Subgroup.subset_closure hu))
    · exact (le_sup_right : D ≤ H ⊔ D) hu
  have hHD : H ⊔ D = ⊤ := by
    apply top_unique
    rw [← hgen]
    exact Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).mpr hs) hHsup
  have hxH : x ∈ H := Subgroup.le_topologicalClosure _
    (Subgroup.subset_closure (Set.mem_insert x _))
  have hyH : y ∈ H := Subgroup.le_topologicalClosure _
    (Subgroup.subset_closure (Set.mem_insert_of_mem x (Set.mem_singleton _)))
  have hwH : ⁅x, y⁆ ∈ H := by
    rw [commutatorElement_def]
    exact H.mul_mem (H.mul_mem (H.mul_mem hxH hyH) (H.inv_mem hxH)) (H.inv_mem hyH)
  exact eq_top_of_sup_derived_eq_top_of_mem_normalGenerator H hH hHD
    (Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.mpr hwH) hH hw) hz

/-- The prescribed lifts of an abelian generating pair may be adjusted by
commutators so that their commutator generates the given peripheral subgroup.
The adjusted pair topologically generates the original metabelian group. -/
theorem exists_generatingPair_of_abelianPair_and_peripheral (x y z : G)
    (hgen : TopologicallyGenerates (({x, y} : Set G) ∪ (D : Set G)))
    (hz : D = (Subgroup.normalClosure ({z} : Set G)).topologicalClosure) :
    ∃ a b : D, ∃ u : ProfiniteIntegerˣ,
      TopologicallyGenerates ({x * a.val, y * b.val} : Set G) ∧
      ⁅x * a.val, y * b.val⁆ =
        profinitePowerHom z (Multiplicative.ofAdd (u : ProfiniteInteger)) := by
  let T := pairConjugationDisplacements x y
  let : IsClosed (T : Set G) := isClosed_pairConjugationDisplacements x y
  let : T2Space (G ⧸ T) := QuotientGroup.instT2Space (H := T)
  let : TotallyDisconnectedSpace (G ⧸ T) :=
    ProCGroups.totallyDisconnectedSpace_quotient_closedNormal T inferInstance
  let q := ContinuousMonoidHom.quotientMk T
  obtain ⟨u, hu⟩ := exists_profiniteUnitPower_eq_of_zpowersClosure_eq (q z) (q ⁅x, y⁆)
    (quotient_pairConjugationDisplacements_zpowers_eq x y z hgen hz)
  let w := profinitePowerHom z (Multiplicative.ofAdd (u : ProfiniteInteger))
  have hw : q w = q ⁅x, y⁆ := by
    change q (profinitePowerHom z (Multiplicative.ofAdd (u : ProfiniteInteger))) = _
    rw [map_profinitePowerHom, hu]
  obtain ⟨a, b, hab⟩ :=
    exists_commutator_corrected_of_quotient_pairConjugationDisplacements x y w hw
  refine ⟨a, b, u, topologicallyGenerates_of_pair_normalGenerator _ _ z ?_ hz ?_, hab⟩
  · let p := QuotientGroup.mk' D
    have ha : p a.val = 1 := (QuotientGroup.eq_one_iff (N := D) _).mpr a.property
    have hb : p b.val = 1 := (QuotientGroup.eq_one_iff (N := D) _).mpr b.property
    apply (topologicallyGenerates_union_closedNormal_iff_quotient
      (Subgroup.isClosed_closedCommutator G)).mpr
    have h := (topologicallyGenerates_union_closedNormal_iff_quotient
      (Subgroup.isClosed_closedCommutator G)).mp hgen
    change TopologicallyGenerates (p '' ({x * a.val, y * b.val} : Set G))
    rw [Set.image_insert_eq, Set.image_singleton, map_mul, map_mul, ha, hb, mul_one, mul_one]
    simpa only [Set.image_insert_eq, Set.image_singleton] using h
  · rw [hab]
    change z ∈ (Subgroup.zpowers (profinitePowerHom z
      (Multiplicative.ofAdd (u : ProfiniteInteger)))).topologicalClosure
    rw [closure_zpowers_profiniteUnitPower]
    exact (Subgroup.zpowers z).le_topologicalClosure (Subgroup.mem_zpowers _)

end ProCGroups.Abelian
