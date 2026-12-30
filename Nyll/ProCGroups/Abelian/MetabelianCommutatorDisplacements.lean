/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.ProfiniteCommutatorPowerCorrection
public import Nyll.ProCGroups.Abelian.TwoGeneratorMetabelianSurjectivity
public import Nyll.ProCGroups.Categorical.QuotientPullbackEquivalences

/-! # Rank-two commutator displacements -/

public section

noncomputable section

namespace ProCGroups.Abelian

open ProCGroups.Generation
open scoped IsMulCommutative commutatorElement

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

local notation "D" => Subgroup.closedCommutator G

variable [IsMulCommutative (Subgroup.closedCommutator G)]

omit [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] in
private theorem normal_conjugationDifference (x : G) : (conjugationDifferenceImage D x).Normal :=
  ⟨fun _ hz g => conjugationDifferenceImage_conj_mem x g hz⟩

/-- The subgroup of commutator displacements in the two chosen directions. -/
def pairConjugationDisplacements (x y : G) : Subgroup G :=
  conjugationDifferenceImage D x ⊔ conjugationDifferenceImage D y

omit [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] in
instance (x y : G) : (pairConjugationDisplacements x y).Normal := by
  let : (conjugationDifferenceImage D x).Normal := normal_conjugationDifference x
  let : (conjugationDifferenceImage D y).Normal := normal_conjugationDifference y
  unfold pairConjugationDisplacements
  infer_instance

omit [TotallyDisconnectedSpace G] in
/-- The two-direction displacement subgroup is closed. -/
theorem isClosed_pairConjugationDisplacements (x y : G) :
    IsClosed (pairConjugationDisplacements x y : Set G) := by
  let : (conjugationDifferenceImage D y).Normal := normal_conjugationDifference y
  exact ProCGroups.Subgroup.isClosed_sup_of_normal _ _
    (isClosed_conjugationDifferenceImage x) (isClosed_conjugationDifferenceImage y)

omit [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] in
private theorem commute_of_derived {g h : G} (hg : g ∈ D) (hh : h ∈ D) : Commute g h :=
  congrArg Subtype.val (mul_comm (⟨g, hg⟩ : D) (⟨h, hh⟩ : D))

omit [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [IsMulCommutative (Subgroup.closedCommutator G)] in
private theorem commutator_mem_derived (x y : G) : ⁅x, y⁆ ∈ D :=
  Subgroup.commutator_le_closedCommutator G
    (Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y))

omit [TotallyDisconnectedSpace G] in
/-- Modulo the two-direction displacements the derived group is central,
provided the two elements generate the abelianization. -/
theorem map_derived_le_center_quotient_pairConjugationDisplacements (x y : G)
    (hgen : TopologicallyGenerates (({x, y} : Set G) ∪ (D : Set G))) :
    let T := pairConjugationDisplacements x y
    (D).map (QuotientGroup.mk' T) ≤ Subgroup.center (G ⧸ T) := by
  intro T
  let : IsClosed (T : Set G) := isClosed_pairConjugationDisplacements x y
  let : T2Space (G ⧸ T) := QuotientGroup.instT2Space (H := T)
  let q : G →* G ⧸ T := QuotientGroup.mk' T
  have hgenQ : TopologicallyGenerates (({q x, q y} : Set (G ⧸ T)) ∪ ((D).map q : Set (G ⧸ T))) := by
    have h := topologicallyGenerates_image_of_continuousSurjective q
      continuous_quotient_mk' (QuotientGroup.mk'_surjective T) hgen
    change TopologicallyGenerates (({q x, q y} : Set (G ⧸ T)) ∪ q '' (D : Set G))
    simpa only [Set.image_union, Set.image_insert_eq, Set.image_singleton] using h
  have hcomm (g d : G) (hd : d ∈ D) (hle : conjugationDifferenceImage D g ≤ T) :
      Commute (q g) (q d) := by
    apply commutatorElement_eq_one_iff_commute.mp
    rw [← map_commutatorElement q]
    exact (QuotientGroup.eq_one_iff (N := T) _).mpr
      (hle ((mem_conjugationDifferenceImage_iff _ _).mpr ⟨⟨d, hd⟩, rfl⟩))
  rintro _ ⟨d, hd, rfl⟩
  apply Subgroup.mem_center_iff.mpr
  intro g
  apply commute_of_topologicallyGenerates hgenQ (q d) _ g
  rintro _ (hz | ⟨z, hz, rfl⟩)
  · rcases Set.mem_insert_iff.mp hz with rfl | hz
    · exact hcomm x d hd le_sup_left
    · rw [Set.mem_singleton_iff.mp hz]
      exact hcomm y d hd le_sup_right
  · exact (commute_of_derived hz hd).map q

omit [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] in
/-- Every element with the same reduction as the basic commutator is an
exact commutator of lifts of the two chosen abelian generators. -/
theorem exists_commutator_corrected_of_quotient_pairConjugationDisplacements
    (x y z : G)
    (hz : QuotientGroup.mk' (pairConjugationDisplacements x y) z =
      QuotientGroup.mk' (pairConjugationDisplacements x y) ⁅x, y⁆) :
    ∃ a b : D, ⁅x * a.val, y * b.val⁆ = z := by
  have hmem : z * ⁅x, y⁆⁻¹ ∈ pairConjugationDisplacements x y :=
    by
      simpa only [div_eq_mul_inv] using (QuotientGroup.eq_iff_div_mem.mp hz)
  let : (conjugationDifferenceImage D y).Normal := normal_conjugationDifference y
  obtain ⟨r, hr, s, hs, hrs⟩ := Subgroup.mem_sup_of_normal_right.mp hmem
  have hr' := conjugationDifferenceImage_conj_mem x y⁻¹ hr
  have hs' := conjugationDifferenceImage_conj_mem y x⁻¹
    ((conjugationDifferenceImage D y).inv_mem hs)
  obtain ⟨b, hb⟩ := (mem_conjugationDifferenceImage_iff _ _).mp hr'
  obtain ⟨a, ha⟩ := (mem_conjugationDifferenceImage_iff _ _).mp hs'
  have hb' : y * ⁅x, b.val⁆ * y⁻¹ = r := by rw [hb, inv_inv]; group
  have ha' : x * ⁅a.val, y⁆ * x⁻¹ = s := by
    rw [← commutatorElement_inv, ha]
    group
  have hc : ⁅a.val, y * b.val⁆ = ⁅a.val, y⁆ := by
    rw [commutatorElement_mul_right_eq_mul_conj,
      commutatorElement_eq_one_iff_commute.mpr (commute_of_derived a.property b.property),
      mul_one, mul_inv_cancel_right]
  have hrs' : r * s * ⁅x, y⁆ = z := by rw [hrs]; group
  let hNormal : (Subgroup.closedCommutator G).Normal := inferInstance
  have hw := commute_of_derived (commutator_mem_derived x y)
    (hNormal.conj_mem _ (commutator_mem_derived x b.val) y)
  have hrsComm : Commute s r := by
    rw [← ha', ← hb']
    apply commute_of_derived
    · exact hNormal.conj_mem _ (commutator_mem_derived a.val y) x
    · exact hNormal.conj_mem _ (commutator_mem_derived x b.val) y
  refine ⟨a, b, ?_⟩
  rw [commutatorElement_mul_left_eq_conj_mul, hc, commutatorElement_mul_right_eq_mul_conj]
  have hmul : ⁅x, y⁆ * y * ⁅x, b.val⁆ * y⁻¹ =
      ⁅x, y⁆ * (y * ⁅x, b.val⁆ * y⁻¹) := by group
  rw [hmul, ha', hw.eq, hb', ← mul_assoc, hrsComm.eq, hrs']

end ProCGroups.Abelian
