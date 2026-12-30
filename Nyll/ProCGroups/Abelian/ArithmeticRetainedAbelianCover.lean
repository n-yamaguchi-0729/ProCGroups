/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/
module

public import Nyll.ProCGroups.Abelian.IntrinsicFirstQuotient
public import Nyll.ProCGroups.Abelian.ArithmeticMetabelianMixedQuotient
public import Nyll.ProCGroups.FiniteStepSolvableQuotients.AbelianCovers

/-!
# Arithmetic abelian cover quotients retained by geometric metabelianization

The cover's arithmetic group, including its original base projection, is retained. The
kernel bound is obtained from the actual geometric derived series of an abelian cover. The
comparison is induced by the original quotient map on every representative; it does not
posit a lift of a metabelian isomorphism.
-/

@[expose] public section
noncomputable section

namespace ProCGroups.Abelian

open MixedAbelianProSigma FiniteStepSolvableQuotients

universe u v w

local instance compactArithmeticRetainedKernel
    {P : Type*} [Group P] [TopologicalSpace P] [CompactSpace P]
    {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [T2Space Γ] (π : P →ₜ* Γ) :
    CompactSpace π.toMonoidHom.ker :=
  (ContinuousMonoidHom.isClosed_ker π).isClosedEmbedding_subtypeVal.compactSpace

local instance compactArithmeticRetainedOpen
    {P : Type*} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [CompactSpace P] (H : OpenSubgroup P) : CompactSpace (H : Subgroup P) :=
  H.isClosed.isClosedEmbedding_subtypeVal.compactSpace

section FirstComparison

variable {P : Type u} {Q : Type v} {Γ : Type w}
    [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P] [T2Space P]
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q]
    [Group Γ] [TopologicalSpace Γ] [T2Space Γ]
    (πP : P →ₜ* Γ) (πQ : Q →ₜ* Γ)
    (f : P →ₜ* Q) (hf : Function.Surjective f) (hbase : ∀ x, πQ (f x) = πP x)

include hf hbase in
omit [IsTopologicalGroup P] [CompactSpace P] [T2Space P]
  [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [T2Space Γ] in
/-- A marked surjection maps the actual geometric kernel onto the target kernel. -/
theorem retainedArithmetic_map_kernel :
    πP.toMonoidHom.ker.map f.toMonoidHom = πQ.toMonoidHom.ker := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (hbase x).trans hx
  · intro hy
    obtain ⟨x, hx⟩ := hf y
    refine ⟨x, ?_, hx⟩
    exact (hbase x).symm.trans ((congrArg πQ hx).trans hy)

/-- A marked surjection whose kernel lies in the first geometric commutator
induces the actual first arithmetic quotient equivalence. -/
def retainedArithmeticFirstEquiv
    (hker : f.toMonoidHom.ker ≤ arithmeticFirstKernel πP.toMonoidHom.ker) :
    ArithmeticFirstQuotient πP.toMonoidHom.ker ≃ₜ*
      ArithmeticFirstQuotient πQ.toMonoidHom.ker :=
  QuotientGroup.mapContinuousMulEquivOfSurjective f hf
    ((arithmeticFirstKernel_map πP.toMonoidHom.ker f).trans
      (congrArg arithmeticFirstKernel (retainedArithmetic_map_kernel πP πQ f hf hbase))) hker

/-- The arithmetic comparison retains the original representative. -/
theorem retainedArithmeticFirstEquiv_apply_mk
    (hker : f.toMonoidHom.ker ≤ arithmeticFirstKernel πP.toMonoidHom.ker) (x : P) :
    retainedArithmeticFirstEquiv πP πQ f hf hbase hker
        (arithmeticFirstMk πP.toMonoidHom.ker x) =
      arithmeticFirstMk πQ.toMonoidHom.ker (f x) := rfl

/-- The retained arithmetic comparison is over the unchanged base group. -/
theorem retainedArithmeticFirstEquiv_over_base
    (hker : f.toMonoidHom.ker ≤ arithmeticFirstKernel πP.toMonoidHom.ker)
    (x : ArithmeticFirstQuotient πP.toMonoidHom.ker) :
    arithmeticFirstProjection πQ (retainedArithmeticFirstEquiv πP πQ f hf hbase hker x) =
      arithmeticFirstProjection πP x := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (arithmeticFirstKernel πP.toMonoidHom.ker) x
  exact hbase x

end FirstComparison

section Cover

variable {P : Type u} {Γ : Type v}
    [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P] [T2Space P]
    [Group Γ] [TopologicalSpace Γ] [T2Space Γ]
    (π : P →ₜ* Γ)
    (H : OpenSubgroup (ArithmeticMetabelianQuotient π.toMonoidHom.ker))

/-- The original arithmetic cover above a subgroup of the geometric metabelian quotient. -/
def arithmeticMetabelianCoverPreimage : OpenSubgroup P :=
  H.comap (arithmeticMetabelianMk π.toMonoidHom.ker).toMonoidHom
    (arithmeticMetabelianMk π.toMonoidHom.ker).continuous

/-- The original arithmetic projection restricted to the original covering group. -/
def arithmeticMetabelianCoverBase :
    (arithmeticMetabelianCoverPreimage π H : Subgroup P) →ₜ* Γ :=
  π.comp ⟨(arithmeticMetabelianCoverPreimage π H : Subgroup P).subtype,
    continuous_subtypeVal⟩

/-- The original quotient restricted to the covering subgroup. -/
def arithmeticMetabelianCoverMap :
    (arithmeticMetabelianCoverPreimage π H : Subgroup P) →ₜ*
      (H : Subgroup (ArithmeticMetabelianQuotient π.toMonoidHom.ker)) :=
  ContinuousMonoidHom.restrictPreimage (arithmeticMetabelianMk π.toMonoidHom.ker)
    (H : Subgroup (ArithmeticMetabelianQuotient π.toMonoidHom.ker))

/-- The arithmetic projection of the subgroup retained by the quotient. -/
def retainedArithmeticCoverBase :
    (H : Subgroup (ArithmeticMetabelianQuotient π.toMonoidHom.ker)) →ₜ* Γ :=
  (arithmeticMetabelianProjection π).comp ⟨H.toSubgroup.subtype, continuous_subtypeVal⟩

omit [CompactSpace P] [T2Space P] [T2Space Γ] in
/-- The kernel lost by geometric metabelianization is already in the original
cover's first geometric commutator whenever that cover is geometrically abelian. -/
theorem arithmeticMetabelianCoverMap_ker_le
    (hfirst : arithmeticFirstKernel π.toMonoidHom.ker ≤
      (arithmeticMetabelianCoverPreimage π H : Subgroup P)) :
    (arithmeticMetabelianCoverMap π H).toMonoidHom.ker ≤
      arithmeticFirstKernel (arithmeticMetabelianCoverBase π H).toMonoidHom.ker := by
  let D := π.toMonoidHom.ker
  let Hpre := arithmeticMetabelianCoverPreimage π H
  let U : OpenSubgroup D := Hpre.comap D.subtype continuous_subtypeVal
  let K := (arithmeticMetabelianCoverBase π H).toMonoidHom.ker
  let e : (U : Subgroup D) →ₜ* K :=
    { toFun z := ⟨⟨z.val.val, z.property⟩, z.val.property⟩
      map_one' := Subtype.ext (Subtype.ext rfl)
      map_mul' _ _ := Subtype.ext (Subtype.ext rfl)
      continuous_toFun :=
        ((continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk
          (fun z => z.property)).subtype_mk (fun z => z.val.property) }
  have hU : topDerivedTop D 1 ≤ (U : Subgroup D) := by
    intro d hd
    exact hfirst ⟨d, hd, rfl⟩
  have hbound : topDerivedTop D 2 ≤
      (topDerivedTop (U : Subgroup D) 1).map (U : Subgroup D).subtype :=
    topDerivedTop_le_openSubgroup_pred_map_of_first_le U (by decide) hU
  intro x hx
  have hxq : arithmeticMetabelianMk D x.val = 1 :=
    congrArg Subtype.val (show arithmeticMetabelianCoverMap π H x = 1 from hx)
  have hxD : x.val ∈ arithmeticSecondDerived D :=
    (QuotientGroup.eq_one_iff (N := arithmeticSecondDerived D) x.val).mp hxq
  obtain ⟨d, hd, hdx⟩ := hxD
  obtain ⟨z, hz, hzd⟩ := hbound hd
  have he : e z ∈ Subgroup.closedCommutator K :=
    topDerived_map_le e 1 ⟨z, hz, rfl⟩
  refine ⟨e z, he, ?_⟩
  apply Subtype.ext
  exact (congrArg Subtype.val hzd).trans hdx

/-- The actual geometrically abelian arithmetic quotient of an abelian cover
is already retained by the original geometric metabelian quotient. -/
def retainedArithmeticAbelianCoverEquiv
    (hfirst : arithmeticFirstKernel π.toMonoidHom.ker ≤
      (arithmeticMetabelianCoverPreimage π H : Subgroup P)) :
    ArithmeticFirstQuotient (arithmeticMetabelianCoverBase π H).toMonoidHom.ker ≃ₜ*
      ArithmeticFirstQuotient (retainedArithmeticCoverBase π H).toMonoidHom.ker :=
  retainedArithmeticFirstEquiv (arithmeticMetabelianCoverBase π H)
    (retainedArithmeticCoverBase π H) (arithmeticMetabelianCoverMap π H)
    (by
      intro y
      obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective (arithmeticSecondDerived π.toMonoidHom.ker)
        y.val
      have hmem : arithmeticMetabelianMk π.toMonoidHom.ker x ∈ H := hx.symm ▸ y.property
      exact ⟨⟨x, hmem⟩, Subtype.ext hx⟩)
    (fun _ => rfl) (arithmeticMetabelianCoverMap_ker_le π H hfirst)

/-- The cover quotient comparison uses the original image of every arithmetic element. -/
theorem retainedArithmeticAbelianCoverEquiv_apply_mk
    (hfirst : arithmeticFirstKernel π.toMonoidHom.ker ≤
      (arithmeticMetabelianCoverPreimage π H : Subgroup P))
    (x : (arithmeticMetabelianCoverPreimage π H : Subgroup P)) :
    retainedArithmeticAbelianCoverEquiv π H hfirst
        (arithmeticFirstMk (arithmeticMetabelianCoverBase π H).toMonoidHom.ker x) =
      arithmeticFirstMk (retainedArithmeticCoverBase π H).toMonoidHom.ker
        (arithmeticMetabelianCoverMap π H x) := rfl

end Cover
end ProCGroups.Abelian
