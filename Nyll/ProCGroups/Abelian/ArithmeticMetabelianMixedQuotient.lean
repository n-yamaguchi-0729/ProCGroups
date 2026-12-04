/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.ArithmeticMixedCongr
public import Nyll.ProCGroups.Abelian.MetabelianMixedQuotient

/-!
# Recovering the arithmetic mixed quotient from the geometric metabelian quotient

For an arithmetic projection `π : P → Γ`, quotient only by the second
closed derived subgroup of its actual kernel. The resulting arithmetic
group still maps to the same `Γ`. Recomputing the mixed quotient from the
kernel of that projection gives the original mixed arithmetic quotient.
The comparison retains original representatives and the marked projection.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.Abelian.MixedAbelianProSigma

open FiniteStepSolvableQuotients

universe u v

section GeometricSubgroup

variable {P : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]


/-- Arithmetic conjugation preserves every embedded geometric derived subgroup. -/
theorem embeddedDerived_normal (D : Subgroup P) (n : ℕ) [D.Normal] :
    ((topDerivedTop D n).map D.subtype).Normal := by
  refine ⟨?_⟩
  rintro x ⟨d, hd, rfl⟩ g
  let c : D →ₜ* D :=
    ContinuousMonoidHom.toContinuousMonoidHom (Subgroup.conjNormalContinuousMulEquiv D g)
  exact ⟨c d, topDerived_map_le c n ⟨d, hd, rfl⟩, rfl⟩

/-- Each embedded derived subgroup of a compact geometric group is closed
in a Hausdorff arithmetic group. -/
theorem embeddedDerived_isClosed (D : Subgroup P) (n : ℕ) [T2Space P] [CompactSpace D] :
    IsClosed ((topDerivedTop D n).map D.subtype : Set P) := by
  have hclosed : IsClosed (topDerivedTop D n : Set D) := inferInstance
  exact (hclosed.isCompact.image
    (show Continuous (D.subtype : D → P) from continuous_subtype_val)).isClosed

/-- The actual second geometric derived subgroup embedded in the arithmetic group. -/
def arithmeticSecondDerived (D : Subgroup P) : Subgroup P :=
  (topDerivedTop D 2).map D.subtype

/-- The embedded second derived subgroup stays inside the original geometric group. -/
theorem arithmeticSecondDerived_le (D : Subgroup P) : arithmeticSecondDerived D ≤ D := by
  rintro x ⟨d, _, rfl⟩
  exact d.property

variable (D : Subgroup P) [D.Normal]

/-- Conjugation by every arithmetic element preserves the geometric second derived subgroup. -/
instance arithmeticSecondDerived_normal : (arithmeticSecondDerived D).Normal :=
  embeddedDerived_normal D 2

/-- The arithmetic quotient with the geometric kernel truncated at two steps. -/
abbrev ArithmeticMetabelianQuotient := P ⧸ arithmeticSecondDerived D

/-- The quotient uses the original arithmetic representatives. -/
def arithmeticMetabelianMk : P →ₜ* ArithmeticMetabelianQuotient D :=
  { toMonoidHom := QuotientGroup.mk' (arithmeticSecondDerived D)
    continuous_toFun := QuotientGroup.continuous_mk }

omit [D.Normal] in
/-- The subgroup killed by geometric metabelianization is closed. -/
theorem arithmeticSecondDerived_isClosed [T2Space P] [CompactSpace D] :
    IsClosed (arithmeticSecondDerived D : Set P) :=
  embeddedDerived_isClosed D 2

instance arithmeticMetabelianQuotient_t2Space [T2Space P] [CompactSpace D] :
    T2Space (ArithmeticMetabelianQuotient D) := by
  have : IsClosed (arithmeticSecondDerived D : Set P) := arithmeticSecondDerived_isClosed D
  infer_instance

end GeometricSubgroup

section ArithmeticProjection

variable {P : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
  {Γ : Type v} [Group Γ] [TopologicalSpace Γ]

/-- The original marked arithmetic projection descends through geometric metabelianization. -/
def arithmeticMetabelianProjection (π : P →ₜ* Γ) :
    ArithmeticMetabelianQuotient π.toMonoidHom.ker →ₜ* Γ :=
  QuotientGroup.liftₜ (arithmeticSecondDerived π.toMonoidHom.ker) π
    (arithmeticSecondDerived_le π.toMonoidHom.ker)

/-- Metabelianization keeps the original arithmetic label of each representative. -/
@[simp] theorem arithmeticMetabelianProjection_apply_mk (π : P →ₜ* Γ) (x : P) :
    arithmeticMetabelianProjection π (arithmeticMetabelianMk π.toMonoidHom.ker x) = π x := rfl

end ArithmeticProjection

local instance compactArithmeticKernel
    {P : Type u} [Group P] [TopologicalSpace P] [CompactSpace P]
    {Γ : Type v} [Group Γ] [TopologicalSpace Γ] [T2Space Γ]
    (π : P →ₜ* Γ) : CompactSpace π.toMonoidHom.ker :=
  (ContinuousMonoidHom.isClosed_ker π).isClosedEmbedding_subtypeVal.compactSpace

section ArithmeticComparison

variable {P Q : Type u}
  [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q]
  {Γ : Type v} [Group Γ] [TopologicalSpace Γ] [T2Space Γ]
  (sigma : Set ℕ) (πP : P →ₜ* Γ) (πQ : Q →ₜ* Γ)
  (f : P →ₜ* Q) (hf : Function.Surjective f) (h : ∀ x, πQ (f x) = πP x)
  (hker : f.toMonoidHom.ker ≤ arithmeticSecondDerived πP.toMonoidHom.ker)

include hf h hker in
/-- The embedded mixed kernel is unchanged after a geometric two-step quotient. -/
theorem arithmeticKernel_eq_comap_of_ker_le_secondDerived :
    arithmeticKernel sigma πP.toMonoidHom.ker =
      (arithmeticKernel sigma πQ.toMonoidHom.ker).comap f.toMonoidHom := by
  let d : πP.toMonoidHom.ker →ₜ* πQ.toMonoidHom.ker :=
    { toFun x := ⟨f x.val, (h x.val).trans x.property⟩
      map_one' := Subtype.ext f.map_one
      map_mul' x y := Subtype.ext (f.map_mul x.val y.val)
      continuous_toFun := (f.continuous_toFun.comp continuous_subtype_val).subtype_mk _ }
  have hd : Function.Surjective d := by
    intro y
    obtain ⟨x, hx⟩ := hf y.val
    have hxP : πP x = 1 :=
      (h x).symm.trans ((congrArg πQ hx).trans y.property)
    exact ⟨⟨x, hxP⟩, Subtype.ext hx⟩
  have hdker : d.toMonoidHom.ker ≤ topDerivedTop πP.toMonoidHom.ker 2 := by
    intro x hx
    have hfx : f x.val = 1 := congrArg Subtype.val (show d x = 1 from hx)
    obtain ⟨y, hy, hyx⟩ := hker hfx
    exact (Subtype.ext hyx : y = x) ▸ hy
  have hN := kernel_eq_comap_of_ker_le_secondDerived sigma d hd hdker
  apply le_antisymm
  · exact arithmeticKernel_le_comap_of_comm sigma πP πQ f (ContinuousMonoidHom.id Γ) h
  · intro x hx
    obtain ⟨y, hy, hyx⟩ := hx
    have hxP : πP x = 1 :=
      (h x).symm.trans ((congrArg πQ hyx).symm.trans y.property)
    let xD : πP.toMonoidHom.ker := ⟨x, hxP⟩
    have hdxy : d xD = y := Subtype.ext hyx.symm
    have hxN : xD ∈ kernel sigma πP.toMonoidHom.ker := by
      apply hN.ge
      change d xD ∈ kernel sigma πQ.toMonoidHom.ker
      rw [hdxy]
      exact hy
    exact ⟨xD, hxN, rfl⟩

/-- The mixed arithmetic comparison induced by an actual quotient map is an isomorphism. -/
def arithmeticMixedEquivOfKerLeSecondDerived :
    ArithmeticQuotient sigma πP.toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma πQ.toMonoidHom.ker := by
  let q := arithmeticMap sigma πP πQ f (ContinuousMonoidHom.id Γ) h
  have hq : Function.Injective q := by
    apply (MonoidHom.ker_eq_bot_iff q.toMonoidHom).mp
    apply (Subgroup.eq_bot_iff_forall _).mpr
    intro z hz
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective
      (arithmeticKernel sigma πP.toMonoidHom.ker) z
    apply (QuotientGroup.eq_one_iff (N := arithmeticKernel sigma πP.toMonoidHom.ker) x).mpr
    apply (arithmeticKernel_eq_comap_of_ker_le_secondDerived sigma πP πQ f hf h hker).ge
    exact (QuotientGroup.eq_one_iff
      (N := arithmeticKernel sigma πQ.toMonoidHom.ker) (f x)).mp hz
  exact ContinuousMulEquiv.ofBijectiveCompactToT2 q.toMonoidHom q.continuous
    ⟨hq, arithmeticMap_surjective sigma πP πQ f (ContinuousMonoidHom.id Γ) h hf⟩

/-- The arithmetic comparison retains the supplied representative. -/
@[simp] theorem arithmeticMixedEquivOfKerLeSecondDerived_apply_mk (x : P) :
    arithmeticMixedEquivOfKerLeSecondDerived sigma πP πQ f hf h hker
        (arithmeticMk sigma πP.toMonoidHom.ker x) =
      arithmeticMk sigma πQ.toMonoidHom.ker (f x) := rfl

/-- The same arithmetic comparison preserves the full original marked projection. -/
theorem arithmeticMixedEquivOfKerLeSecondDerived_over_base
    (x : ArithmeticQuotient sigma πP.toMonoidHom.ker) :
    arithmeticProjection sigma πQ
        (arithmeticMixedEquivOfKerLeSecondDerived sigma πP πQ f hf h hker x) =
      arithmeticProjection sigma πP x :=
  arithmeticMap_over_base sigma πP πQ f (ContinuousMonoidHom.id Γ) h x

end ArithmeticComparison

section MetabelianComparison

variable {P : Type u}
  [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P] [T2Space P]
  {Γ : Type v} [Group Γ] [TopologicalSpace Γ] [T2Space Γ]
  (sigma : Set ℕ) (π : P →ₜ* Γ)

/-- Geometric two-step input determines the original mixed arithmetic quotient,
using its actual geometric kernel and the same marked base group. -/
def arithmeticMetabelianMixedEquiv :
    ArithmeticQuotient sigma π.toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma (arithmeticMetabelianProjection π).toMonoidHom.ker :=
  arithmeticMixedEquivOfKerLeSecondDerived sigma π (arithmeticMetabelianProjection π)
    (arithmeticMetabelianMk π.toMonoidHom.ker)
    (QuotientGroup.mk'_surjective (arithmeticSecondDerived π.toMonoidHom.ker))
    (fun _ => rfl)
    (fun x hx =>
      (QuotientGroup.eq_one_iff (N := arithmeticSecondDerived π.toMonoidHom.ker) x).mp hx)

/-- The metabelian-to-mixed comparison commutes with the retained arithmetic projection. -/
theorem arithmeticMetabelianMixedEquiv_over_base
    (x : ArithmeticQuotient sigma π.toMonoidHom.ker) :
    arithmeticProjection sigma (arithmeticMetabelianProjection π)
        (arithmeticMetabelianMixedEquiv sigma π x) = arithmeticProjection sigma π x :=
  arithmeticMixedEquivOfKerLeSecondDerived_over_base sigma π (arithmeticMetabelianProjection π)
    (arithmeticMetabelianMk π.toMonoidHom.ker)
    (QuotientGroup.mk'_surjective (arithmeticSecondDerived π.toMonoidHom.ker))
    (fun _ => rfl)
    (fun x hx =>
      (QuotientGroup.eq_one_iff (N := arithmeticSecondDerived π.toMonoidHom.ker) x).mp hx) x

end MetabelianComparison


section MetabelianTransport

variable {P Q : Type u}
  [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P] [T2Space P]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q]
  {Γ : Type v} [Group Γ] [TopologicalSpace Γ] [T2Space Γ]
  (sigma : Set ℕ) (πP : P →ₜ* Γ) (πQ : Q →ₜ* Γ)
  (e : ArithmeticMetabelianQuotient πP.toMonoidHom.ker ≃ₜ*
    ArithmeticMetabelianQuotient πQ.toMonoidHom.ker)
  (he : ∀ x, arithmeticMetabelianProjection πQ (e x) = arithmeticMetabelianProjection πP x)

include he in
omit [CompactSpace P] [T2Space P] [CompactSpace Q] [T2Space Q] [T2Space Γ] in
/-- A marked metabelian isomorphism preserves the actual geometric kernels. -/
theorem metabelianKernel_map_equiv :
    (arithmeticMetabelianProjection πP).toMonoidHom.ker.map e.toMulEquiv.toMonoidHom =
      (arithmeticMetabelianProjection πQ).toMonoidHom.ker := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (he x).trans hx
  · intro hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    exact (he (e.symm y)).symm.trans
      ((congrArg (arithmeticMetabelianProjection πQ) (e.apply_symm_apply y)).trans hy)

/-- Construct the original mixed isomorphism from an isomorphism of the marked
geometrically two-step quotients. This does not require a lift to the full groups. -/
def mixedEquivOfMetabelian :
    ArithmeticQuotient sigma πP.toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma πQ.toMonoidHom.ker :=
  (arithmeticMetabelianMixedEquiv sigma πP).trans
    ((arithmeticCongr sigma
      (arithmeticMetabelianProjection πP).toMonoidHom.ker
      (arithmeticMetabelianProjection πQ).toMonoidHom.ker e
      (metabelianKernel_map_equiv πP πQ e he)).trans
        (arithmeticMetabelianMixedEquiv sigma πQ).symm)

/-- The reconstructed mixed isomorphism preserves the same original arithmetic labels. -/
theorem mixedEquivOfMetabelian_over_base
    (x : ArithmeticQuotient sigma πP.toMonoidHom.ker) :
    arithmeticProjection sigma πQ (mixedEquivOfMetabelian sigma πP πQ e he x) =
      arithmeticProjection sigma πP x := by
  let mP := arithmeticMetabelianMixedEquiv sigma πP
  let mQ := arithmeticMetabelianMixedEquiv sigma πQ
  let eM := arithmeticCongr sigma
    (arithmeticMetabelianProjection πP).toMonoidHom.ker
    (arithmeticMetabelianProjection πQ).toMonoidHom.ker e
    (metabelianKernel_map_equiv πP πQ e he)
  change arithmeticProjection sigma πQ (mQ.symm (eM (mP x))) = _
  calc
    arithmeticProjection sigma πQ (mQ.symm (eM (mP x))) =
        arithmeticProjection sigma (arithmeticMetabelianProjection πQ) (eM (mP x)) :=
      (arithmeticMetabelianMixedEquiv_over_base sigma πQ (mQ.symm (eM (mP x)))).symm.trans
        (congrArg (arithmeticProjection sigma (arithmeticMetabelianProjection πQ))
          (mQ.apply_symm_apply (eM (mP x))))
    _ = arithmeticProjection sigma (arithmeticMetabelianProjection πP) (mP x) :=
      arithmeticCongr_over_base sigma
        (arithmeticMetabelianProjection πP) (arithmeticMetabelianProjection πQ) e
        (metabelianKernel_map_equiv πP πQ e he) he (mP x)
    _ = arithmeticProjection sigma πP x := arithmeticMetabelianMixedEquiv_over_base sigma πP x

end MetabelianTransport


section MetabelianMaps

variable {P Q : Type u}
  [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P] [T2Space P]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q]
  {Γ : Type v} [Group Γ] [TopologicalSpace Γ] [T2Space Γ]
  (sigma : Set ℕ) (πP : P →ₜ* Γ) (πQ : Q →ₜ* Γ)
  (f : ArithmeticMetabelianQuotient πP.toMonoidHom.ker →ₜ*
    ArithmeticMetabelianQuotient πQ.toMonoidHom.ker)
  (h : ∀ x, arithmeticMetabelianProjection πQ (f x) = arithmeticMetabelianProjection πP x)

/-- An arbitrary marked map on the geometric two-step quotients induces
an original mixed arithmetic map, without a lift to the full groups. -/
def mixedMapOfMetabelian :
    ArithmeticQuotient sigma πP.toMonoidHom.ker →ₜ*
      ArithmeticQuotient sigma πQ.toMonoidHom.ker :=
  (ContinuousMonoidHom.toContinuousMonoidHom (arithmeticMetabelianMixedEquiv sigma πQ).symm).comp
    ((arithmeticMap sigma (arithmeticMetabelianProjection πP)
      (arithmeticMetabelianProjection πQ) f (ContinuousMonoidHom.id Γ) h).comp
        (ContinuousMonoidHom.toContinuousMonoidHom (arithmeticMetabelianMixedEquiv sigma πP)))

/-- Comparison with the two-step groups intertwines the induced mixed map. -/
@[simp] theorem mixedMapOfMetabelian_compare
    (x : ArithmeticQuotient sigma πP.toMonoidHom.ker) :
    arithmeticMetabelianMixedEquiv sigma πQ (mixedMapOfMetabelian sigma πP πQ f h x) =
      arithmeticMap sigma (arithmeticMetabelianProjection πP)
        (arithmeticMetabelianProjection πQ) f (ContinuousMonoidHom.id Γ) h
        (arithmeticMetabelianMixedEquiv sigma πP x) :=
  (arithmeticMetabelianMixedEquiv sigma πQ).apply_symm_apply _

/-- The original arithmetic projection is preserved by the induced map. -/
theorem mixedMapOfMetabelian_over_base
    (x : ArithmeticQuotient sigma πP.toMonoidHom.ker) :
    arithmeticProjection sigma πQ (mixedMapOfMetabelian sigma πP πQ f h x) =
      arithmeticProjection sigma πP x := by
  calc
    arithmeticProjection sigma πQ (mixedMapOfMetabelian sigma πP πQ f h x) =
        arithmeticProjection sigma (arithmeticMetabelianProjection πQ)
          (arithmeticMetabelianMixedEquiv sigma πQ (mixedMapOfMetabelian sigma πP πQ f h x)) :=
      (arithmeticMetabelianMixedEquiv_over_base sigma πQ _).symm
    _ = arithmeticProjection sigma (arithmeticMetabelianProjection πP)
        (arithmeticMetabelianMixedEquiv sigma πP x) := by
      rw [mixedMapOfMetabelian_compare]
      exact arithmeticMap_over_base sigma (arithmeticMetabelianProjection πP)
        (arithmeticMetabelianProjection πQ) f (ContinuousMonoidHom.id Γ) h _
    _ = arithmeticProjection sigma πP x := arithmeticMetabelianMixedEquiv_over_base sigma πP x

/-- A surjective marked two-step map gives a surjective original mixed map. -/
theorem mixedMapOfMetabelian_surjective (hf : Function.Surjective f) :
    Function.Surjective (mixedMapOfMetabelian sigma πP πQ f h) :=
  (arithmeticMetabelianMixedEquiv sigma πQ).symm.surjective.comp
    ((arithmeticMap_surjective sigma (arithmeticMetabelianProjection πP)
      (arithmeticMetabelianProjection πQ) f (ContinuousMonoidHom.id Γ) h hf).comp
        (arithmeticMetabelianMixedEquiv sigma πP).surjective)

end MetabelianMaps

section MetabelianMapLaws

variable {P : Type u}
  [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P] [T2Space P]
  {Γ : Type v} [Group Γ] [TopologicalSpace Γ] [T2Space Γ]
  (sigma : Set ℕ) (πP : P →ₜ* Γ)

/-- Identity two-step maps induce identity mixed maps. -/
@[simp] theorem mixedMapOfMetabelian_id :
    mixedMapOfMetabelian sigma πP πP (ContinuousMonoidHom.id _) (fun _ => rfl) =
      ContinuousMonoidHom.id _ := by
  apply ContinuousMonoidHom.ext
  intro x
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (arithmeticKernel sigma πP.toMonoidHom.ker) x
  exact (arithmeticMetabelianMixedEquiv sigma πP).symm_apply_apply
    (arithmeticMk sigma πP.toMonoidHom.ker g)

variable {Q R : Type u}
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q]
  [Group R] [TopologicalSpace R] [IsTopologicalGroup R] [CompactSpace R] [T2Space R]
  (πQ : Q →ₜ* Γ) (πR : R →ₜ* Γ)
  (f : ArithmeticMetabelianQuotient πP.toMonoidHom.ker →ₜ*
    ArithmeticMetabelianQuotient πQ.toMonoidHom.ker)
  (h : ∀ x, arithmeticMetabelianProjection πQ (f x) = arithmeticMetabelianProjection πP x)
  (g : ArithmeticMetabelianQuotient πQ.toMonoidHom.ker →ₜ*
    ArithmeticMetabelianQuotient πR.toMonoidHom.ker)
  (hg : ∀ x, arithmeticMetabelianProjection πR (g x) = arithmeticMetabelianProjection πQ x)

/-- Composition of the actual two-step maps is retained by mixed transport. -/
theorem mixedMapOfMetabelian_comp :
    mixedMapOfMetabelian sigma πP πR (g.comp f) (fun x => (hg (f x)).trans (h x)) =
      (mixedMapOfMetabelian sigma πQ πR g hg).comp (mixedMapOfMetabelian sigma πP πQ f h) := by
  apply ContinuousMonoidHom.ext
  intro x
  apply (arithmeticMetabelianMixedEquiv sigma πR).injective
  let hcomp : ∀ y, arithmeticMetabelianProjection πR ((g.comp f) y) =
      arithmeticMetabelianProjection πP y := fun y => (hg (f y)).trans (h y)
  change arithmeticMetabelianMixedEquiv sigma πR
      (mixedMapOfMetabelian sigma πP πR (g.comp f) hcomp x) =
    arithmeticMetabelianMixedEquiv sigma πR
      (mixedMapOfMetabelian sigma πQ πR g hg (mixedMapOfMetabelian sigma πP πQ f h x))
  rw [mixedMapOfMetabelian_compare, mixedMapOfMetabelian_compare, mixedMapOfMetabelian_compare]
  obtain ⟨z, hz⟩ := QuotientGroup.mk'_surjective
    (arithmeticKernel sigma (arithmeticMetabelianProjection πP).toMonoidHom.ker)
    (arithmeticMetabelianMixedEquiv sigma πP x)
  rw [← hz]
  rfl

end MetabelianMapLaws

end ProCGroups.Abelian.MixedAbelianProSigma
