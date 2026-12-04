/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.ArithmeticMetabelianMixedQuotient
public import Nyll.ProCGroups.Abelian.FirstCoverCovariance
public import Nyll.ProCGroups.Abelian.IntrinsicFirstQuotient
public import Mathlib.Tactic.Group
public import Nyll.ProCGroups.Topologies.Conjugation
public import Nyll.ProCGroups.FiniteStepSolvableQuotients.AbelianCovers

/-!
# Original mixed arithmetic groups of abelian covers from three-step input

The geometric third derived subgroup is killed in the original arithmetic
extension. For an open subgroup containing the first geometric commutator
of this quotient, the actual preimage cover has the same mixed arithmetic
group as the given open subgroup. The restricted kernel bound is proved
from the closed derived series, not supplied as a comparison hypothesis.
A marked three-step isomorphism transports these subgroups and their mixed
groups.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.Abelian.MixedAbelianProSigma

open FiniteStepSolvableQuotients

universe u v w

section ThreeStepQuotient

variable {P : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]

/-- The original geometric third derived subgroup, embedded in the arithmetic group. -/
def arithmeticThirdDerived (D : Subgroup P) : Subgroup P :=
  (topDerivedTop D 3).map D.subtype

/-- The embedded third derived subgroup remains geometric. -/
theorem arithmeticThirdDerived_le (D : Subgroup P) : arithmeticThirdDerived D ≤ D := by
  rintro x ⟨d, _, rfl⟩
  exact d.property

variable (D : Subgroup P) [D.Normal]

/-- Arithmetic conjugation preserves the third geometric derived subgroup. -/
instance arithmeticThirdDerived_normal : (arithmeticThirdDerived D).Normal :=
  embeddedDerived_normal D 3

/-- The three-step quotient retains the full original arithmetic base. -/
abbrev ArithmeticThreeStepQuotient := P ⧸ arithmeticThirdDerived D

/-- The original quotient map to the geometric three-step arithmetic group. -/
def arithmeticThreeStepMk : P →ₜ* ArithmeticThreeStepQuotient D :=
  ContinuousMonoidHom.quotientMk (arithmeticThirdDerived D)

/-- Closedness of the killed geometric subgroup gives a Hausdorff quotient. -/
instance arithmeticThreeStepQuotient_t2Space [T2Space P] [CompactSpace D] :
    T2Space (ArithmeticThreeStepQuotient D) := by
  have : IsClosed (arithmeticThirdDerived D : Set P) := embeddedDerived_isClosed D 3
  infer_instance

end ThreeStepQuotient

section ThreeStepProjection

variable {P : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
  {Γ : Type v} [Group Γ] [TopologicalSpace Γ]

/-- The actual marked arithmetic projection on the three-step quotient. -/
def arithmeticThreeStepProjection (π : P →ₜ* Γ) :
    ArithmeticThreeStepQuotient π.toMonoidHom.ker →ₜ* Γ :=
  QuotientGroup.liftₜ (arithmeticThirdDerived π.toMonoidHom.ker) π
    (arithmeticThirdDerived_le π.toMonoidHom.ker)

/-- The marked quotient projection keeps the original arithmetic labels. -/
@[simp] theorem arithmeticThreeStepProjection_apply_mk (π : P →ₜ* Γ) (x : P) :
    arithmeticThreeStepProjection π (arithmeticThreeStepMk π.toMonoidHom.ker x) = π x := rfl

end ThreeStepProjection

/-- An open subgroup carries the topological-group instance of its underlying subgroup. -/
local instance threeStepOpenSubgroupTopologicalGroup
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (H : OpenSubgroup G) : IsTopologicalGroup H :=
  inferInstanceAs (IsTopologicalGroup H.toSubgroup)

/-- Open subgroups of compact topological groups are compact. -/
local instance threeStepOpenSubgroupCompact
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    (H : OpenSubgroup G) : CompactSpace H :=
  (openSubgroup_isClosed H).isClosedEmbedding_subtypeVal.compactSpace

/-- The actual kernel of a map from a compact group to a Hausdorff group is compact. -/
local instance threeStepKernelCompact
    {P : Type u} [Group P] [TopologicalSpace P] [CompactSpace P]
    {Γ : Type v} [Group Γ] [TopologicalSpace Γ] [T2Space Γ]
    (π : P →ₜ* Γ) : CompactSpace π.toMonoidHom.ker :=
  (ContinuousMonoidHom.isClosed_ker π).isClosedEmbedding_subtypeVal.compactSpace

section ActualCover

variable {P : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
  {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
  (π : P →ₜ* Γ) (H : OpenSubgroup (ArithmeticThreeStepQuotient π.toMonoidHom.ker))

/-- The cover in the full arithmetic group is the literal preimage. -/
abbrev threeStepCoverPreimage : OpenSubgroup P :=
  preimageOpenSubgroup (arithmeticThreeStepMk π.toMonoidHom.ker) H

/-- A normal quotient-cover subgroup has normal original preimage. -/
instance threeStepCoverPreimage_normal [H.toSubgroup.Normal] :
    (threeStepCoverPreimage π H).toSubgroup.Normal :=
  (inferInstance : H.toSubgroup.Normal).comap
    (arithmeticThreeStepMk π.toMonoidHom.ker).toMonoidHom

/-- Its geometric part is the literal preimage inside the original geometric kernel. -/
abbrev threeStepCoverGeometricPreimage : OpenSubgroup π.toMonoidHom.ker :=
  preimageOpenSubgroup
    ((arithmeticThreeStepMk π.toMonoidHom.ker).comp
      (ContinuousMonoidHom.subtype π.toMonoidHom.ker)) H

/-- The original arithmetic projection restricted to the actual cover. -/
def threeStepCoverOriginalProjection : threeStepCoverPreimage π H →ₜ* Γ :=
  π.comp (ContinuousMonoidHom.subtype (threeStepCoverPreimage π H).toSubgroup)

/-- The arithmetic projection on the cover subgroup in the three-step quotient. -/
def threeStepCoverQuotientProjection : H →ₜ* Γ :=
  (arithmeticThreeStepProjection π).comp (ContinuousMonoidHom.subtype H.toSubgroup)

/-- The original quotient restricts to the actual preimage cover. -/
def threeStepCoverMap : threeStepCoverPreimage π H →ₜ* H :=
  ContinuousMonoidHom.restrictPreimage (arithmeticThreeStepMk π.toMonoidHom.ker) H.toSubgroup

/-- Every element of the quotient-cover subgroup has an original representative. -/
theorem threeStepCoverMap_surjective : Function.Surjective (threeStepCoverMap π H) :=
  ContinuousMonoidHom.restrictPreimage_surjective _
    (QuotientGroup.mk'_surjective (arithmeticThirdDerived π.toMonoidHom.ker)) H.toSubgroup

/-- The cover restriction commutes with the original arithmetic projection. -/
@[simp] theorem threeStepCoverMap_over_base (x : threeStepCoverPreimage π H) :
    threeStepCoverQuotientProjection π H (threeStepCoverMap π H x) =
      threeStepCoverOriginalProjection π H x := rfl

variable (hfirst : arithmeticFirstKernel (arithmeticThreeStepProjection π).toMonoidHom.ker ≤
  H.toSubgroup)

include hfirst in
/-- Intrinsic abelian-cover membership in the three-step group supplies the
original geometric commutator inclusion. -/
theorem firstDerived_le_threeStepCoverGeometricPreimage :
    topDerivedTop π.toMonoidHom.ker 1 ≤ (threeStepCoverGeometricPreimage π H).toSubgroup := by
  let a : π.toMonoidHom.ker →ₜ* (arithmeticThreeStepProjection π).toMonoidHom.ker :=
    { toFun x := ⟨arithmeticThreeStepMk π.toMonoidHom.ker x.val, x.property⟩
      map_one' := Subtype.ext (arithmeticThreeStepMk π.toMonoidHom.ker).map_one
      map_mul' x y := Subtype.ext ((arithmeticThreeStepMk π.toMonoidHom.ker).map_mul x.val y.val)
      continuous_toFun :=
        ((arithmeticThreeStepMk π.toMonoidHom.ker).continuous.comp
          continuous_subtype_val).subtype_mk _ }
  intro x hx
  exact hfirst ⟨a x, topDerived_map_le a 1 ⟨x, hx, rfl⟩, rfl⟩

include hfirst in
/-- The actual restricted three-step kernel lies in the cover's second
geometric derived subgroup. The ambient-to-cover shift is proved here. -/
theorem threeStepCoverMap_ker_le_secondDerived :
    (threeStepCoverMap π H).toMonoidHom.ker ≤
      arithmeticSecondDerived (threeStepCoverOriginalProjection π H).toMonoidHom.ker := by
  let D := π.toMonoidHom.ker
  let G := threeStepCoverGeometricPreimage π H
  let K := (threeStepCoverOriginalProjection π H).toMonoidHom.ker
  have hbound : topDerivedTop D 3 ≤ (topDerivedTop G 2).map G.toSubgroup.subtype :=
    topDerivedTop_le_openSubgroup_pred_map_of_first_le G (by decide : 1 ≤ 3)
      (firstDerived_le_threeStepCoverGeometricPreimage π H hfirst)
  have hcont : Continuous (fun x : G => x.val.val) :=
    continuous_subtype_val.comp continuous_subtype_val
  let i : G →ₜ* K :=
    { toFun x := ⟨⟨x.val.val, x.property⟩, x.val.property⟩
      map_one' := rfl
      map_mul' _ _ := rfl
      continuous_toFun := (hcont.subtype_mk _).subtype_mk _ }
  intro x hx
  have hqx : arithmeticThreeStepMk D x.val = 1 :=
    congrArg Subtype.val (show threeStepCoverMap π H x = 1 from hx)
  obtain ⟨d, hd, hdx⟩ :=
    (QuotientGroup.eq_one_iff (N := arithmeticThirdDerived D) x.val).mp hqx
  obtain ⟨y, hy, hyd⟩ := hbound hd
  refine ⟨i y, topDerived_map_le i 2 ⟨y, hy, rfl⟩, ?_⟩
  apply Subtype.ext
  exact (congrArg Subtype.val hyd).trans hdx

variable [CompactSpace P] [T2Space P] [T2Space Γ] (sigma : Set ℕ)

/-- The three-step subgroup determines the mixed arithmetic group of its
actual cover, including the original geometric kernel and arithmetic base. -/
def threeStepCoverMixedEquiv :
    ArithmeticQuotient sigma (threeStepCoverOriginalProjection π H).toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma (threeStepCoverQuotientProjection π H).toMonoidHom.ker :=
  arithmeticMixedEquivOfKerLeSecondDerived sigma
    (threeStepCoverOriginalProjection π H) (threeStepCoverQuotientProjection π H)
    (threeStepCoverMap π H) (threeStepCoverMap_surjective π H)
    (threeStepCoverMap_over_base π H) (threeStepCoverMap_ker_le_secondDerived π H hfirst)

/-- Mixed cover comparison is the restricted quotient map on original representatives. -/
@[simp] theorem threeStepCoverMixedEquiv_apply_mk (x : threeStepCoverPreimage π H) :
    threeStepCoverMixedEquiv π H hfirst sigma
      (arithmeticMk sigma (threeStepCoverOriginalProjection π H).toMonoidHom.ker x) =
    arithmeticMk sigma (threeStepCoverQuotientProjection π H).toMonoidHom.ker
      (threeStepCoverMap π H x) := rfl

/-- Mixed cover comparison preserves the full original marked arithmetic base. -/
theorem threeStepCoverMixedEquiv_over_base
    (x : ArithmeticQuotient sigma (threeStepCoverOriginalProjection π H).toMonoidHom.ker) :
    arithmeticProjection sigma (threeStepCoverQuotientProjection π H)
        (threeStepCoverMixedEquiv π H hfirst sigma x) =
      arithmeticProjection sigma (threeStepCoverOriginalProjection π H) x :=
  arithmeticMixedEquivOfKerLeSecondDerived_over_base sigma
    (threeStepCoverOriginalProjection π H) (threeStepCoverQuotientProjection π H)
    (threeStepCoverMap π H) (threeStepCoverMap_surjective π H)
    (threeStepCoverMap_over_base π H) (threeStepCoverMap_ker_le_secondDerived π H hfirst) x

end ActualCover


section CoverPreimageTransport

variable {P : Type u} {Q : Type w}
  [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
  {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
  (πP : P →ₜ* Γ) (πQ : Q →ₜ* Γ)
  (e : ArithmeticThreeStepQuotient πP.toMonoidHom.ker ≃ₜ*
    ArithmeticThreeStepQuotient πQ.toMonoidHom.ker)
  (H : OpenSubgroup (ArithmeticThreeStepQuotient πP.toMonoidHom.ker))

/-- The corresponding target cover is constructed as the inverse image
under the inverse of the given three-step isomorphism. -/
abbrev transportThreeStepCover : OpenSubgroup (ArithmeticThreeStepQuotient πQ.toMonoidHom.ker) :=
  preimageOpenSubgroup (ContinuousMonoidHom.toContinuousMonoidHom e.symm) H

/-- Transport of a normal three-step cover remains normal. -/
instance transportThreeStepCover_normal [H.toSubgroup.Normal] :
    (transportThreeStepCover πP πQ e H).toSubgroup.Normal :=
  (inferInstance : H.toSubgroup.Normal).comap e.symm.toMulEquiv.toMonoidHom

end CoverPreimageTransport


section MarkedCoverTransport

variable {P Q : Type u}
  [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P] [T2Space P]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q]
  {Γ : Type v} [Group Γ] [TopologicalSpace Γ] [T2Space Γ]
  (πP : P →ₜ* Γ) (πQ : Q →ₜ* Γ)
  (e : ArithmeticThreeStepQuotient πP.toMonoidHom.ker ≃ₜ*
    ArithmeticThreeStepQuotient πQ.toMonoidHom.ker)
  (he : ∀ x, arithmeticThreeStepProjection πQ (e x) = arithmeticThreeStepProjection πP x)
  (H : OpenSubgroup (ArithmeticThreeStepQuotient πP.toMonoidHom.ker))

include he in
omit [CompactSpace P] [T2Space P] [CompactSpace Q] [T2Space Q] [T2Space Γ] in
/-- The marked three-step isomorphism identifies the literal geometric kernels. -/
theorem threeStepKernel_map_equiv :
    (arithmeticThreeStepProjection πP).toMonoidHom.ker.map e.toMulEquiv.toMonoidHom =
      (arithmeticThreeStepProjection πQ).toMonoidHom.ker := by
  have hker : (arithmeticThreeStepProjection πP).toMonoidHom.ker =
      ((arithmeticThreeStepProjection πQ).toMonoidHom.ker).comap e.toMulEquiv.toMonoidHom := by
    ext x
    change arithmeticThreeStepProjection πP x = 1 ↔ arithmeticThreeStepProjection πQ (e x) = 1
    rw [he x]
  rw [hker, Subgroup.map_comap_eq_self_of_surjective e.surjective]

variable (hfirst : arithmeticFirstKernel (arithmeticThreeStepProjection πP).toMonoidHom.ker ≤
  H.toSubgroup)

include he hfirst in
/-- The target abelian-cover condition follows from the source condition
and the actual marked isomorphism; it is not an additional hypothesis. -/
theorem transportThreeStepCover_first :
    arithmeticFirstKernel (arithmeticThreeStepProjection πQ).toMonoidHom.ker ≤
      (transportThreeStepCover πP πQ e H).toSubgroup := by
  have hmap : (arithmeticFirstKernel (arithmeticThreeStepProjection πP).toMonoidHom.ker).map
      e.toMulEquiv.toMonoidHom =
      arithmeticFirstKernel (arithmeticThreeStepProjection πQ).toMonoidHom.ker :=
    (arithmeticFirstKernel_map (arithmeticThreeStepProjection πP).toMonoidHom.ker
      (ContinuousMonoidHom.toContinuousMonoidHom e)).trans
        (congrArg arithmeticFirstKernel (threeStepKernel_map_equiv πP πQ e he))
  intro y hy
  obtain ⟨x, hx, hxy⟩ := hmap.ge hy
  change e.symm y ∈ H
  rw [← hxy]
  change e.symm (e x) ∈ H
  rw [e.symm_apply_apply]
  exact hfirst hx

/-- Restriction of the supplied isomorphism to the constructed cover subgroups. -/
def threeStepCoverQuotientEquiv : H ≃ₜ* transportThreeStepCover πP πQ e H :=
  subgroupEquivOfMem e H.toSubgroup (transportThreeStepCover πP πQ e H).toSubgroup (by
    intro x
    change x ∈ H ↔ e.symm (e x) ∈ H
    rw [e.symm_apply_apply])

include he in
omit [CompactSpace P] [T2Space P] [CompactSpace Q] [T2Space Q] [T2Space Γ] in
/-- The restricted cover isomorphism preserves the entire arithmetic base. -/
theorem threeStepCoverQuotientEquiv_over_base (x : H) :
    threeStepCoverQuotientProjection πQ (transportThreeStepCover πP πQ e H)
        (threeStepCoverQuotientEquiv πP πQ e H x) = threeStepCoverQuotientProjection πP H x :=
  he x.val

include he in
omit [CompactSpace P] [T2Space P] [CompactSpace Q] [T2Space Q] [T2Space Γ] in
/-- Matched covers have exactly the same arithmetic image in the original
base group. Surjectivity onto each quotient-cover subgroup supplies the
original representatives; no lift of the three-step isomorphism is needed. -/
theorem threeStepCoverOriginalProjection_range_eq :
    (threeStepCoverOriginalProjection πP H).toMonoidHom.range =
      (threeStepCoverOriginalProjection πQ
        (transportThreeStepCover πP πQ e H)).toMonoidHom.range := by
  let H₂ := transportThreeStepCover πP πQ e H
  let t := threeStepCoverQuotientEquiv πP πQ e H
  ext γ
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := threeStepCoverMap_surjective πQ H₂
      (t (threeStepCoverMap πP H x))
    refine ⟨y, ?_⟩
    calc
      threeStepCoverOriginalProjection πQ H₂ y =
          threeStepCoverQuotientProjection πQ H₂ (threeStepCoverMap πQ H₂ y) := rfl
      _ = threeStepCoverQuotientProjection πQ H₂
          (t (threeStepCoverMap πP H x)) := congrArg _ hy
      _ = threeStepCoverOriginalProjection πP H x :=
        threeStepCoverQuotientEquiv_over_base πP πQ e he H _
  · rintro ⟨y, rfl⟩
    obtain ⟨x, hx⟩ := threeStepCoverMap_surjective πP H
      (t.symm (threeStepCoverMap πQ H₂ y))
    have hxy : t (threeStepCoverMap πP H x) = threeStepCoverMap πQ H₂ y := by
      rw [hx, t.apply_symm_apply]
    refine ⟨x, ?_⟩
    calc
      threeStepCoverOriginalProjection πP H x =
          threeStepCoverQuotientProjection πQ H₂
            (t (threeStepCoverMap πP H x)) :=
        (threeStepCoverQuotientEquiv_over_base πP πQ e he H
          (threeStepCoverMap πP H x)).symm
      _ = threeStepCoverOriginalProjection πQ H₂ y := congrArg _ hxy

include he in
omit [CompactSpace P] [T2Space P] [CompactSpace Q] [T2Space Q] [T2Space Γ] in
/-- The actual geometric kernels of the corresponding quotient-cover groups agree. -/
theorem threeStepCoverQuotientKernel_map :
    (threeStepCoverQuotientProjection πP H).toMonoidHom.ker.map
        (threeStepCoverQuotientEquiv πP πQ e H).toMulEquiv.toMonoidHom =
      (threeStepCoverQuotientProjection πQ
        (transportThreeStepCover πP πQ e H)).toMonoidHom.ker := by
  have hker : (threeStepCoverQuotientProjection πP H).toMonoidHom.ker =
      ((threeStepCoverQuotientProjection πQ
        (transportThreeStepCover πP πQ e H)).toMonoidHom.ker).comap
        (threeStepCoverQuotientEquiv πP πQ e H).toMulEquiv.toMonoidHom := by
    ext x
    change threeStepCoverQuotientProjection πP H x = 1 ↔
      threeStepCoverQuotientProjection πQ (transportThreeStepCover πP πQ e H)
        (threeStepCoverQuotientEquiv πP πQ e H x) = 1
    rw [threeStepCoverQuotientEquiv_over_base πP πQ e he H x]
  rw [hker, Subgroup.map_comap_eq_self_of_surjective
    (threeStepCoverQuotientEquiv πP πQ e H).surjective]

variable (sigma : Set ℕ)

/-- A marked three-step isomorphism determines an isomorphism of the
original mixed arithmetic groups of the corresponding abelian covers. -/
def threeStepCoverMixedTransport :
    ArithmeticQuotient sigma (threeStepCoverOriginalProjection πP H).toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma
        (threeStepCoverOriginalProjection πQ (transportThreeStepCover πP πQ e H)).toMonoidHom.ker :=
  (threeStepCoverMixedEquiv πP H hfirst sigma).trans
    ((arithmeticCongr sigma
      (threeStepCoverQuotientProjection πP H).toMonoidHom.ker
      (threeStepCoverQuotientProjection πQ (transportThreeStepCover πP πQ e H)).toMonoidHom.ker
      (threeStepCoverQuotientEquiv πP πQ e H) (threeStepCoverQuotientKernel_map πP πQ e he H)).trans
      (threeStepCoverMixedEquiv πQ (transportThreeStepCover πP πQ e H)
        (transportThreeStepCover_first πP πQ e he H hfirst) sigma).symm)

/-- Transport of original cover mixed groups commutes with their marked arithmetic projections. -/
theorem threeStepCoverMixedTransport_over_base
    (x : ArithmeticQuotient sigma (threeStepCoverOriginalProjection πP H).toMonoidHom.ker) :
    arithmeticProjection sigma
      (threeStepCoverOriginalProjection πQ (transportThreeStepCover πP πQ e H))
        (threeStepCoverMixedTransport πP πQ e he H hfirst sigma x) =
      arithmeticProjection sigma (threeStepCoverOriginalProjection πP H) x := by
  let H₂ := transportThreeStepCover πP πQ e H
  let hf₂ := transportThreeStepCover_first πP πQ e he H hfirst
  let mP := threeStepCoverMixedEquiv πP H hfirst sigma
  let mQ := threeStepCoverMixedEquiv πQ H₂ hf₂ sigma
  let c := arithmeticCongr sigma
    (threeStepCoverQuotientProjection πP H).toMonoidHom.ker
    (threeStepCoverQuotientProjection πQ H₂).toMonoidHom.ker
    (threeStepCoverQuotientEquiv πP πQ e H) (threeStepCoverQuotientKernel_map πP πQ e he H)
  change arithmeticProjection sigma (threeStepCoverOriginalProjection πQ H₂)
    (mQ.symm (c (mP x))) = _
  calc
    arithmeticProjection sigma (threeStepCoverOriginalProjection πQ H₂)
        (mQ.symm (c (mP x))) =
      arithmeticProjection sigma (threeStepCoverQuotientProjection πQ H₂) (c (mP x)) :=
      (threeStepCoverMixedEquiv_over_base πQ H₂ hf₂ sigma (mQ.symm (c (mP x)))).symm.trans
        (congrArg (arithmeticProjection sigma (threeStepCoverQuotientProjection πQ H₂))
          (mQ.apply_symm_apply (c (mP x))))
    _ = arithmeticProjection sigma (threeStepCoverQuotientProjection πP H) (mP x) :=
      arithmeticCongr_over_base sigma (threeStepCoverQuotientProjection πP H)
        (threeStepCoverQuotientProjection πQ H₂) (threeStepCoverQuotientEquiv πP πQ e H)
        (threeStepCoverQuotientKernel_map πP πQ e he H)
        (threeStepCoverQuotientEquiv_over_base πP πQ e he H) (mP x)
    _ = arithmeticProjection sigma (threeStepCoverOriginalProjection πP H) x :=
      threeStepCoverMixedEquiv_over_base πP H hfirst sigma x

/-- Matching the original three-step representatives determines the mixed
cover transport on original representatives. -/
theorem threeStepCoverMixedTransport_apply_mk_of_threeStep_eq
    (x : threeStepCoverPreimage πP H)
    (y : threeStepCoverPreimage πQ (transportThreeStepCover πP πQ e H))
    (hxy : arithmeticThreeStepMk πQ.toMonoidHom.ker y.val =
      e (arithmeticThreeStepMk πP.toMonoidHom.ker x.val)) :
    threeStepCoverMixedTransport πP πQ e he H hfirst sigma
        (arithmeticMk sigma (threeStepCoverOriginalProjection πP H).toMonoidHom.ker x) =
      arithmeticMk sigma
        (threeStepCoverOriginalProjection πQ
          (transportThreeStepCover πP πQ e H)).toMonoidHom.ker y := by
  let H₂ := transportThreeStepCover πP πQ e H
  let hf₂ := transportThreeStepCover_first πP πQ e he H hfirst
  let mP := threeStepCoverMixedEquiv πP H hfirst sigma
  let mQ := threeStepCoverMixedEquiv πQ H₂ hf₂ sigma
  let c := arithmeticCongr sigma
    (threeStepCoverQuotientProjection πP H).toMonoidHom.ker
    (threeStepCoverQuotientProjection πQ H₂).toMonoidHom.ker
    (threeStepCoverQuotientEquiv πP πQ e H) (threeStepCoverQuotientKernel_map πP πQ e he H)
  apply mQ.injective
  change mQ (mQ.symm (c (mP (arithmeticMk sigma
    (threeStepCoverOriginalProjection πP H).toMonoidHom.ker x)))) = _
  rw [mQ.apply_symm_apply]
  change c (arithmeticMk sigma (threeStepCoverQuotientProjection πP H).toMonoidHom.ker
      (threeStepCoverMap πP H x)) =
    arithmeticMk sigma (threeStepCoverQuotientProjection πQ H₂).toMonoidHom.ker
      (threeStepCoverMap πQ H₂ y)
  rw [arithmeticCongr_apply_mk]
  apply congrArg (arithmeticMk sigma (threeStepCoverQuotientProjection πQ H₂).toMonoidHom.ker)
  apply Subtype.ext
  exact hxy.symm

/-- Matched ambient elements conjugate matched cover representatives to
matched representatives. Consequently the original mixed cover transport
intertwines their actual deck monodromy. -/
theorem threeStepCoverMixedTransport_conjugation_mk
    [H.toSubgroup.Normal]
    (g : P) (h : Q)
    (hgh : arithmeticThreeStepMk πQ.toMonoidHom.ker h =
      e (arithmeticThreeStepMk πP.toMonoidHom.ker g))
    (x : threeStepCoverPreimage πP H)
    (y : threeStepCoverPreimage πQ (transportThreeStepCover πP πQ e H))
    (hxy : arithmeticThreeStepMk πQ.toMonoidHom.ker y.val =
      e (arithmeticThreeStepMk πP.toMonoidHom.ker x.val)) :
    threeStepCoverMixedTransport πP πQ e he H hfirst sigma
        (arithmeticMk sigma (threeStepCoverOriginalProjection πP H).toMonoidHom.ker
          (MulAut.conjNormal g x)) =
      arithmeticMk sigma
        (threeStepCoverOriginalProjection πQ
          (transportThreeStepCover πP πQ e H)).toMonoidHom.ker
        (MulAut.conjNormal h y) := by
  apply threeStepCoverMixedTransport_apply_mk_of_threeStep_eq πP πQ e he H hfirst sigma
  change arithmeticThreeStepMk πQ.toMonoidHom.ker (h * y.val * h⁻¹) =
    e (arithmeticThreeStepMk πP.toMonoidHom.ker (g * x.val * g⁻¹))
  simp only [map_mul, map_inv, hgh, hxy]

/-- Every original ambient element has a matched target lift, and every
original cover representative has a matched target representative whose
mixed class and conjugated mixed class are both transported by the same map. -/
theorem exists_threeStepCoverMixedTransport_conjugation_lift
    [H.toSubgroup.Normal] (g : P) :
    ∃ h : Q, πQ h = πP g ∧
      ∀ x : threeStepCoverPreimage πP H,
        ∃ y : threeStepCoverPreimage πQ (transportThreeStepCover πP πQ e H),
          threeStepCoverMixedTransport πP πQ e he H hfirst sigma
              (arithmeticMk sigma (threeStepCoverOriginalProjection πP H).toMonoidHom.ker x) =
            arithmeticMk sigma
              (threeStepCoverOriginalProjection πQ
                (transportThreeStepCover πP πQ e H)).toMonoidHom.ker y ∧
          threeStepCoverMixedTransport πP πQ e he H hfirst sigma
              (arithmeticMk sigma (threeStepCoverOriginalProjection πP H).toMonoidHom.ker
                (MulAut.conjNormal g x)) =
            arithmeticMk sigma
              (threeStepCoverOriginalProjection πQ
                (transportThreeStepCover πP πQ e H)).toMonoidHom.ker
              (MulAut.conjNormal h y) := by
  obtain ⟨h, hh⟩ := QuotientGroup.mk'_surjective (arithmeticThirdDerived πQ.toMonoidHom.ker)
    (e (arithmeticThreeStepMk πP.toMonoidHom.ker g))
  have hgh : arithmeticThreeStepMk πQ.toMonoidHom.ker h =
      e (arithmeticThreeStepMk πP.toMonoidHom.ker g) := hh
  have hbase : πQ h = πP g := by
    change arithmeticThreeStepProjection πQ (arithmeticThreeStepMk πQ.toMonoidHom.ker h) = _
    rw [hgh, he, arithmeticThreeStepProjection_apply_mk]
  refine ⟨h, hbase, ?_⟩
  intro x
  obtain ⟨y, hy⟩ := threeStepCoverMap_surjective πQ (transportThreeStepCover πP πQ e H)
    (threeStepCoverQuotientEquiv πP πQ e H (threeStepCoverMap πP H x))
  have hxy : arithmeticThreeStepMk πQ.toMonoidHom.ker y.val =
      e (arithmeticThreeStepMk πP.toMonoidHom.ker x.val) := congrArg Subtype.val hy
  exact ⟨y,
    threeStepCoverMixedTransport_apply_mk_of_threeStep_eq πP πQ e he H hfirst sigma x y hxy,
    threeStepCoverMixedTransport_conjugation_mk πP πQ e he H hfirst sigma g h hgh x y hxy⟩

/-- The characteristic first map of the actual mixed transport on
original three-step cover subgroups. -/
def threeStepCoverFirstTransport :
    ArithmeticFirstQuotient (threeStepCoverOriginalProjection πP H).toMonoidHom.ker ≃ₜ*
      ArithmeticFirstQuotient
        (threeStepCoverOriginalProjection πQ (transportThreeStepCover πP πQ e H)).toMonoidHom.ker :=
  firstEquivOfMarked sigma (threeStepCoverOriginalProjection πP H)
    (threeStepCoverOriginalProjection πQ (transportThreeStepCover πP πQ e H))
    (threeStepCoverMixedTransport πP πQ e he H hfirst sigma)
    (threeStepCoverMixedTransport_over_base πP πQ e he H hfirst sigma)

/-- The first transport retains every pair of matching original representatives. -/
theorem threeStepCoverFirstTransport_mk_of_threeStep_eq
    (x : threeStepCoverPreimage πP H)
    (y : threeStepCoverPreimage πQ (transportThreeStepCover πP πQ e H))
    (hxy : arithmeticThreeStepMk πQ.toMonoidHom.ker y.val =
      e (arithmeticThreeStepMk πP.toMonoidHom.ker x.val)) :
    threeStepCoverFirstTransport πP πQ e he H hfirst sigma
        (arithmeticFirstMk (threeStepCoverOriginalProjection πP H).toMonoidHom.ker x) =
      arithmeticFirstMk
        (threeStepCoverOriginalProjection πQ (transportThreeStepCover πP πQ e H)).toMonoidHom.ker
        y := by
  change firstEquivOfMarked sigma _ _ _ _
    (firstProjection _ sigma (arithmeticMk sigma _ x)) = _
  rw [firstEquivOfMarked_firstProjection,
    threeStepCoverMixedTransport_apply_mk_of_threeStep_eq πP πQ e he H hfirst sigma x y hxy]
  rfl

/-- The first transport intertwines the original ambient conjugations
because their original three-step representatives agree. -/
theorem threeStepCoverFirstTransport_conjugation_mk
    [H.toSubgroup.Normal] (g : P) (h : Q)
    (hgh : arithmeticThreeStepMk πQ.toMonoidHom.ker h =
      e (arithmeticThreeStepMk πP.toMonoidHom.ker g))
    (x : threeStepCoverPreimage πP H)
    (y : threeStepCoverPreimage πQ (transportThreeStepCover πP πQ e H))
    (hxy : arithmeticThreeStepMk πQ.toMonoidHom.ker y.val =
      e (arithmeticThreeStepMk πP.toMonoidHom.ker x.val)) :
    threeStepCoverFirstTransport πP πQ e he H hfirst sigma
        (arithmeticFirstMk (threeStepCoverOriginalProjection πP H).toMonoidHom.ker
          (MulAut.conjNormal g x)) =
      arithmeticFirstMk
        (threeStepCoverOriginalProjection πQ (transportThreeStepCover πP πQ e H)).toMonoidHom.ker
        (MulAut.conjNormal h y) := by
  apply threeStepCoverFirstTransport_mk_of_threeStep_eq πP πQ e he H hfirst sigma
  change arithmeticThreeStepMk πQ.toMonoidHom.ker (h * y.val * h⁻¹) =
    e (arithmeticThreeStepMk πP.toMonoidHom.ker (g * x.val * g⁻¹))
  simp only [map_mul, map_inv, hgh, hxy]

/-- The two native deck-pointing corrections and a first-inner realization
combine to a single inner correction between the two composite maps.
The deck comparison is deduced from matching original three-step labels. -/
theorem threeStepCoverFirstTransport_inner_deck_square
    [H.toSubgroup.Normal] (g : P) (h : Q)
    (hgh : arithmeticThreeStepMk πQ.toMonoidHom.ker h =
      e (arithmeticThreeStepMk πP.toMonoidHom.ker g))
    (dP : MulAut (ArithmeticFirstQuotient
      (threeStepCoverOriginalProjection πP H).toMonoidHom.ker))
    (dQ : MulAut (ArithmeticFirstQuotient
      (threeStepCoverOriginalProjection πQ
        (transportThreeStepCover πP πQ e H)).toMonoidHom.ker))
    (δP : ArithmeticFirstQuotient (threeStepCoverOriginalProjection πP H).toMonoidHom.ker)
    (δQ : ArithmeticFirstQuotient (threeStepCoverOriginalProjection πQ
      (transportThreeStepCover πP πQ e H)).toMonoidHom.ker)
    (hdP : ∀ x : threeStepCoverPreimage πP H,
      dP (arithmeticFirstMk (threeStepCoverOriginalProjection πP H).toMonoidHom.ker x) =
        δP * arithmeticFirstMk (threeStepCoverOriginalProjection πP H).toMonoidHom.ker
          (MulAut.conjNormal g x) * δP⁻¹)
    (hdQ : ∀ y : threeStepCoverPreimage πQ (transportThreeStepCover πP πQ e H),
      dQ (arithmeticFirstMk (threeStepCoverOriginalProjection πQ
        (transportThreeStepCover πP πQ e H)).toMonoidHom.ker y) =
        δQ * arithmeticFirstMk (threeStepCoverOriginalProjection πQ
          (transportThreeStepCover πP πQ e H)).toMonoidHom.ker
            (MulAut.conjNormal h y) * δQ⁻¹)
    (R : ArithmeticFirstQuotient (threeStepCoverOriginalProjection πP H).toMonoidHom.ker ≃*
      ArithmeticFirstQuotient (threeStepCoverOriginalProjection πQ
        (transportThreeStepCover πP πQ e H)).toMonoidHom.ker)
    (cR : ArithmeticFirstQuotient (threeStepCoverOriginalProjection πQ
      (transportThreeStepCover πP πQ e H)).toMonoidHom.ker)
    (hR : ∀ z, R z = cR * threeStepCoverFirstTransport πP πQ e he H hfirst sigma z * cR⁻¹) :
    ∃ δ, ∀ z, dQ (R z) = δ * R (dP z) * δ⁻¹ := by
  let E := threeStepCoverFirstTransport πP πQ e he H hfirst sigma
  have hcore (z) : E (dP z) =
      E δP * δQ⁻¹ * dQ (E z) * δQ * (E δP)⁻¹ := by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective
      (arithmeticFirstKernel (threeStepCoverOriginalProjection πP H).toMonoidHom.ker) z
    obtain ⟨y, hy⟩ := threeStepCoverMap_surjective πQ (transportThreeStepCover πP πQ e H)
      (threeStepCoverQuotientEquiv πP πQ e H (threeStepCoverMap πP H x))
    have hxy : arithmeticThreeStepMk πQ.toMonoidHom.ker y.val =
        e (arithmeticThreeStepMk πP.toMonoidHom.ker x.val) := congrArg Subtype.val hy
    have hx := threeStepCoverFirstTransport_mk_of_threeStep_eq
      πP πQ e he H hfirst sigma x y hxy
    have hc := threeStepCoverFirstTransport_conjugation_mk
      πP πQ e he H hfirst sigma g h hgh x y hxy
    change E (dP (arithmeticFirstMk
      (threeStepCoverOriginalProjection πP H).toMonoidHom.ker x)) =
      E δP * δQ⁻¹ * dQ (E (arithmeticFirstMk
        (threeStepCoverOriginalProjection πP H).toMonoidHom.ker x)) * δQ * (E δP)⁻¹
    rw [hdP, map_mul, map_mul, map_inv]
    change E δP * E _ * (E δP)⁻¹ = _
    rw [show E (arithmeticFirstMk _ (MulAut.conjNormal g x)) = _ from hc,
      show E (arithmeticFirstMk _ x) = _ from hx, hdQ]
    group
  refine ⟨(dQ cR * δQ) * (cR * E δP)⁻¹, ?_⟩
  intro z
  rw [hR z, map_mul, map_mul, map_inv, hR (dP z)]
  change dQ cR * dQ (E z) * (dQ cR)⁻¹ = _
  rw [hcore z]
  group

/-- The characteristic first map of an actual mixed cover isomorphism
agrees with the original three-step first transport whenever its original
representatives have the constructed three-step labels. No equality of
first maps is an additional premise. -/
theorem threeStepCoverFirstTransport_actual_first_square
    {C D : Type u}
    [Group C] [TopologicalSpace C] [IsTopologicalGroup C] [CompactSpace C] [T2Space C]
    [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D] [T2Space D]
    {ΓC : Type*} [Group ΓC] [TopologicalSpace ΓC] [T2Space ΓC]
    (πC : C →ₜ* ΓC) (πD : D →ₜ* ΓC)
    (eC : C ≃ₜ* threeStepCoverPreimage πP H)
    (eD : D ≃ₜ* threeStepCoverPreimage πQ (transportThreeStepCover πP πQ e H))
    (ιC : ArithmeticFirstQuotient πC.toMonoidHom.ker ≃*
      ArithmeticFirstQuotient (threeStepCoverOriginalProjection πP H).toMonoidHom.ker)
    (ιD : ArithmeticFirstQuotient πD.toMonoidHom.ker ≃*
      ArithmeticFirstQuotient (threeStepCoverOriginalProjection πQ
        (transportThreeStepCover πP πQ e H)).toMonoidHom.ker)
    (hιC : ∀ z, ιC (arithmeticFirstMk πC.toMonoidHom.ker z) =
      arithmeticFirstMk (threeStepCoverOriginalProjection πP H).toMonoidHom.ker (eC z))
    (hιD : ∀ z, ιD (arithmeticFirstMk πD.toMonoidHom.ker z) =
      arithmeticFirstMk (threeStepCoverOriginalProjection πQ
        (transportThreeStepCover πP πQ e H)).toMonoidHom.ker (eD z))
    (q : ArithmeticQuotient sigma πC.toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma πD.toMonoidHom.ker)
    (hq : ∀ z, arithmeticProjection sigma πD (q z) = arithmeticProjection sigma πC z)
    (hrep : ∀ (z : C) (w : D),
      arithmeticThreeStepMk πQ.toMonoidHom.ker (eD w).val =
        e (arithmeticThreeStepMk πP.toMonoidHom.ker (eC z).val) →
      q (arithmeticMk sigma πC.toMonoidHom.ker z) = arithmeticMk sigma πD.toMonoidHom.ker w)
    (z : ArithmeticFirstQuotient πC.toMonoidHom.ker) :
    ιD (firstEquivOfMarked sigma πC πD q hq z) =
      threeStepCoverFirstTransport πP πQ e he H hfirst sigma (ιC z) := by
  obtain ⟨c, rfl⟩ := QuotientGroup.mk'_surjective (arithmeticFirstKernel πC.toMonoidHom.ker) z
  obtain ⟨y, hy⟩ := threeStepCoverMap_surjective πQ (transportThreeStepCover πP πQ e H)
    (threeStepCoverQuotientEquiv πP πQ e H (threeStepCoverMap πP H (eC c)))
  let d := eD.symm y
  have hmatch : arithmeticThreeStepMk πQ.toMonoidHom.ker (eD d).val =
      e (arithmeticThreeStepMk πP.toMonoidHom.ker (eC c).val) := by
    rw [show eD d = y from eD.apply_symm_apply y]
    exact congrArg Subtype.val hy
  have hfirstMap : firstEquivOfMarked sigma πC πD q hq
      (arithmeticFirstMk πC.toMonoidHom.ker c) = arithmeticFirstMk πD.toMonoidHom.ker d := by
    change firstEquivOfMarked sigma πC πD q hq
      (firstProjection _ sigma (arithmeticMk sigma _ c)) = _
    rw [firstEquivOfMarked_firstProjection, hrep c d hmatch]
    rfl
  change ιD (firstEquivOfMarked sigma πC πD q hq
    (arithmeticFirstMk πC.toMonoidHom.ker c)) =
      threeStepCoverFirstTransport πP πQ e he H hfirst sigma
        (ιC (arithmeticFirstMk πC.toMonoidHom.ker c))
  rw [hfirstMap, hιD, hιC]
  exact (threeStepCoverFirstTransport_mk_of_threeStep_eq
    πP πQ e he H hfirst sigma (eC c) (eD d) hmatch).symm

include he hfirst in
/-- Original cover inclusions construct their mixed transport even when
the covers are marked over a larger constant field. Injective restriction
of the arithmetic base identifies the geometric kernels; both original
representatives and the full-constant arithmetic projection are retained. -/
theorem exists_threeStepCoverMixedTransport_of_restricted_markings
    {C D : Type u} {ΓC : Type*}
    [Group C] [TopologicalSpace C] [IsTopologicalGroup C] [CompactSpace C] [T2Space C]
    [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D] [T2Space D]
    [Group ΓC] [TopologicalSpace ΓC] [T2Space ΓC]
    (πC : C →ₜ* ΓC) (πD : D →ₜ* ΓC)
    (r : ΓC →* Γ) (hr : Function.Injective r)
    (eC : C ≃ₜ* threeStepCoverPreimage πP H)
    (eD : D ≃ₜ* threeStepCoverPreimage πQ (transportThreeStepCover πP πQ e H))
    (hC : ∀ z, threeStepCoverOriginalProjection πP H (eC z) = r (πC z))
    (hD : ∀ z, threeStepCoverOriginalProjection πQ (transportThreeStepCover πP πQ e H)
      (eD z) = r (πD z)) :
    ∃ q : ArithmeticQuotient sigma πC.toMonoidHom.ker ≃ₜ*
        ArithmeticQuotient sigma πD.toMonoidHom.ker,
      (∀ z, arithmeticProjection sigma πD (q z) = arithmeticProjection sigma πC z) ∧
      ∀ (z : C) (w : D),
        arithmeticThreeStepMk πQ.toMonoidHom.ker (eD w).val =
          e (arithmeticThreeStepMk πP.toMonoidHom.ker (eC z).val) →
        q (arithmeticMk sigma πC.toMonoidHom.ker z) = arithmeticMk sigma πD.toMonoidHom.ker w := by
  let ρC := threeStepCoverOriginalProjection πP H
  let ρD := threeStepCoverOriginalProjection πQ (transportThreeStepCover πP πQ e H)
  have hkC : πC.toMonoidHom.ker.map eC.toMonoidHom = ρC.toMonoidHom.ker := by
    apply Subgroup.ext
    intro z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (hC x).trans ((congrArg r hx).trans r.map_one)
    · intro hz
      refine ⟨eC.symm z, ?_, eC.apply_symm_apply z⟩
      apply hr
      change r (πC (eC.symm z)) = r 1
      rw [← hC, eC.apply_symm_apply, map_one]
      exact hz
  have hkD : πD.toMonoidHom.ker.map eD.toMonoidHom = ρD.toMonoidHom.ker := by
    apply Subgroup.ext
    intro z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (hD x).trans ((congrArg r hx).trans r.map_one)
    · intro hz
      refine ⟨eD.symm z, ?_, eD.apply_symm_apply z⟩
      apply hr
      change r (πD (eD.symm z)) = r 1
      rw [← hD, eD.apply_symm_apply, map_one]
      exact hz
  let cC := arithmeticCongr sigma πC.toMonoidHom.ker ρC.toMonoidHom.ker eC hkC
  let cD := arithmeticCongr sigma πD.toMonoidHom.ker ρD.toMonoidHom.ker eD hkD
  let M := threeStepCoverMixedTransport πP πQ e he H hfirst sigma
  have hcC (z : ArithmeticQuotient sigma πC.toMonoidHom.ker) :
      arithmeticProjection sigma ρC (cC z) = r (arithmeticProjection sigma πC z) := by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (arithmeticKernel sigma πC.toMonoidHom.ker) z
    exact hC x
  have hcD (z : ArithmeticQuotient sigma πD.toMonoidHom.ker) :
      arithmeticProjection sigma ρD (cD z) = r (arithmeticProjection sigma πD z) := by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (arithmeticKernel sigma πD.toMonoidHom.ker) z
    exact hD x
  refine ⟨cC.trans (M.trans cD.symm), ?_, ?_⟩
  · intro z
    apply hr
    change r (arithmeticProjection sigma πD (cD.symm (M (cC z)))) =
      r (arithmeticProjection sigma πC z)
    rw [← hcD, cD.apply_symm_apply]
    exact (threeStepCoverMixedTransport_over_base πP πQ e he H hfirst sigma (cC z)).trans
      (hcC z)
  · intro z w hzw
    apply cD.injective
    change cD (cD.symm (M (cC (arithmeticMk sigma πC.toMonoidHom.ker z)))) =
      cD (arithmeticMk sigma πD.toMonoidHom.ker w)
    rw [cD.apply_symm_apply, arithmeticCongr_apply_mk, arithmeticCongr_apply_mk]
    exact threeStepCoverMixedTransport_apply_mk_of_threeStep_eq
      πP πQ e he H hfirst sigma (eC z) (eD w) hzw

end MarkedCoverTransport

section ThreeStepMixedComparison

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The third geometric derived subgroup lies in the second one in the
original arithmetic group. -/
theorem arithmeticThirdDerived_le_secondDerived (D : Subgroup G) :
    arithmeticThirdDerived D ≤ arithmeticSecondDerived D := by
  rintro z ⟨d, hd, rfl⟩
  exact ⟨d, topDerivedTop_antitone (G := D) (by decide : 2 ≤ 3) hd, rfl⟩

variable [CompactSpace G] [T2Space G]
  {Λ : Type v} [Group Λ] [TopologicalSpace Λ] [T2Space Λ]
  (sigma : Set ℕ) (π : G →ₜ* Λ)

/-- The original three-step quotient kills no additional information in
the mixed quotient: its actual quotient kernel already lies in the second
geometric derived subgroup. -/
def arithmeticThreeStepMixedEquiv :
    ArithmeticQuotient sigma π.toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma (arithmeticThreeStepProjection π).toMonoidHom.ker :=
  arithmeticMixedEquivOfKerLeSecondDerived sigma π (arithmeticThreeStepProjection π)
    (arithmeticThreeStepMk π.toMonoidHom.ker)
    (QuotientGroup.mk'_surjective (arithmeticThirdDerived π.toMonoidHom.ker))
    (fun _ => rfl) (fun z hz => arithmeticThirdDerived_le_secondDerived π.toMonoidHom.ker
      ((QuotientGroup.eq_one_iff (N := arithmeticThirdDerived π.toMonoidHom.ker) z).mp hz))

/-- The direct three-step comparison retains the original arithmetic marking. -/
theorem arithmeticThreeStepMixedEquiv_over_base
    (z : ArithmeticQuotient sigma π.toMonoidHom.ker) :
    arithmeticProjection sigma (arithmeticThreeStepProjection π)
        (arithmeticThreeStepMixedEquiv sigma π z) = arithmeticProjection sigma π z :=
  arithmeticMixedEquivOfKerLeSecondDerived_over_base sigma π (arithmeticThreeStepProjection π)
    (arithmeticThreeStepMk π.toMonoidHom.ker)
    (QuotientGroup.mk'_surjective (arithmeticThirdDerived π.toMonoidHom.ker))
    (fun _ => rfl) (fun z hz => arithmeticThirdDerived_le_secondDerived π.toMonoidHom.ker
      ((QuotientGroup.eq_one_iff (N := arithmeticThirdDerived π.toMonoidHom.ker) z).mp hz)) z

variable {J : Type u} [Group J] [TopologicalSpace J] [IsTopologicalGroup J]
  [CompactSpace J] [T2Space J] (ρ : J →ₜ* Λ)
  (a : ArithmeticThreeStepQuotient π.toMonoidHom.ker ≃ₜ*
    ArithmeticThreeStepQuotient ρ.toMonoidHom.ker)
  (ha : ∀ z, arithmeticThreeStepProjection ρ (a z) = arithmeticThreeStepProjection π z)

/-- A marked isomorphism of the original three-step groups induces an
isomorphism of their original mixed groups, without a full-group lift. -/
def mixedEquivOfThreeStep :
    ArithmeticQuotient sigma π.toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma ρ.toMonoidHom.ker :=
  (arithmeticThreeStepMixedEquiv sigma π).trans
    ((arithmeticCongr sigma (arithmeticThreeStepProjection π).toMonoidHom.ker
      (arithmeticThreeStepProjection ρ).toMonoidHom.ker a
      (threeStepKernel_map_equiv π ρ a ha)).trans
      (arithmeticThreeStepMixedEquiv sigma ρ).symm)

/-- The induced mixed isomorphism is over the same original arithmetic group. -/
theorem mixedEquivOfThreeStep_over_base
    (z : ArithmeticQuotient sigma π.toMonoidHom.ker) :
    arithmeticProjection sigma ρ (mixedEquivOfThreeStep sigma π ρ a ha z) =
      arithmeticProjection sigma π z := by
  let m := arithmeticThreeStepMixedEquiv sigma π
  let n := arithmeticThreeStepMixedEquiv sigma ρ
  let b := arithmeticCongr sigma (arithmeticThreeStepProjection π).toMonoidHom.ker
    (arithmeticThreeStepProjection ρ).toMonoidHom.ker a (threeStepKernel_map_equiv π ρ a ha)
  change arithmeticProjection sigma ρ (n.symm (b (m z))) = _
  calc
    arithmeticProjection sigma ρ (n.symm (b (m z))) =
        arithmeticProjection sigma (arithmeticThreeStepProjection ρ) (b (m z)) :=
      (arithmeticThreeStepMixedEquiv_over_base sigma ρ _).symm.trans
        (congrArg (arithmeticProjection sigma (arithmeticThreeStepProjection ρ))
          (n.apply_symm_apply _))
    _ = arithmeticProjection sigma (arithmeticThreeStepProjection π) (m z) :=
      arithmeticCongr_over_base sigma (arithmeticThreeStepProjection π)
        (arithmeticThreeStepProjection ρ) a (threeStepKernel_map_equiv π ρ a ha) ha (m z)
    _ = arithmeticProjection sigma π z := arithmeticThreeStepMixedEquiv_over_base sigma π z

end ThreeStepMixedComparison

end ProCGroups.Abelian.MixedAbelianProSigma
