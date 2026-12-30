/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CrowellExactSequence.FoxBoundary
public import Nyll.ProCGroups.FoxDifferential.Completed.Continuous.Free.Continuity
public import Nyll.ProCGroups.FoxDifferential.Completed.Continuous.Naturality
public import Nyll.ProCGroups.FoxDifferential.Common.Jacobian
public import Nyll.ProCGroups.Generation.Basic
public import Nyll.ProCGroups.FiniteStepSolvableQuotients.Commutators.DerivedSeriesAndQuotients

/-!
# The actual pro-p metabelian Fox chain rule

Continuous crossed homomorphisms are determined by topological generators. This gives the
semilinear Fox action on the actual metabelian quotient, without treating a free pro-p group
as a free profinite group. The coefficient endomorphism is induced by the original
endomorphism through the actual abelianization and completed group algebra.
-/

@[expose] public section

noncomputable section

namespace FoxDifferential.CrossedHom

/-- Continuous crossed homomorphisms with the same action are determined by any
set of topological generators. No freeness or target pro-C hypothesis is needed. -/
theorem ext_of_topologicallyGenerates
    {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup A] [TopologicalSpace A] [T2Space A]
    {action : G →* Multiplicative (AddAut A)}
    {S : Set G} (hS : ProCGroups.Generation.TopologicallyGenerates S)
    (d e : CrossedHom action) (hd : Continuous d) (he : Continuous e)
    (hgen : ∀ g ∈ S, d g = e g) : d = e := by
  let K : Subgroup G :=
    { carrier := {g | d g = e g}
      one_mem' := by change d 1 = e 1; rw [map_one, map_one]
      mul_mem' := by
        intro g h hg hh
        change d (g * h) = e (g * h)
        rw [map_mul, map_mul, hg, hh]
      inv_mem' := by
        intro g hg
        change d g⁻¹ = e g⁻¹
        rw [map_inv, map_inv, hg] }
  have hKclosed : IsClosed (K : Set G) := isClosed_eq hd he
  have hsub : Subgroup.closure S ≤ K := (Subgroup.closure_le K).mpr hgen
  have htop : (⊤ : Subgroup G) ≤ K := by
    have h := Subgroup.topologicalClosure_minimal _ hsub hKclosed
    rw [hS] at h
    exact h
  exact CrossedHom.ext fun g => htop (Subgroup.mem_top g)

end FoxDifferential.CrossedHom

namespace CrowellExactSequence

open FoxDifferential ProCGroups ProCGroups.ProC
open ProCGroups.FiniteStepSolvableQuotients

universe u

variable (p : ℕ) [Fact p.Prime]
variable (sourceData : FreeProC.EpimorphicallyFreeProCGroupOnConvergingSetData.{u, u}
  (FiniteGroupClass.pGroup p))
variable {r : ℕ} (hbasis : Cardinal.mk sourceData.basis = r)

local notation "𝓜" => MaxSolvQuot sourceData.carrier 2
local notation "𝓐" => TopologicalAbelianization sourceData.carrier
local notation "Λ" => ZCCompletedGroupAlgebra (FiniteGroupClass.pGroup p) 𝓐
local notation "D" => freeProPMetabelianFoxVector p sourceData hbasis
local notation "s" => freeProPMetabelianFoxScalar p sourceData hbasis

/-- The actual projection from the metabelian quotient to the original abelianization. -/
def freeProPMetabelianAbelianProjection : 𝓜 →ₜ* 𝓐 where
  toMonoidHom := SemidirectProduct.rightHom.comp
    (freeProPMetabelianMagnusHom p sourceData hbasis)
  continuous_toFun := by
    apply (QuotientGroup.isQuotientMap_mk (topDerivedTop sourceData.carrier 2)).continuous_iff.mpr
    exact (ProCGroups.Abelian.TopologicalAbelianization.mkₜ sourceData.carrier).continuous

/-- The induced abelian endomorphism keeps the original metabelian endomorphism. -/
def freeProPMetabelianAbelianMap (η : 𝓜 →ₜ* 𝓜) : 𝓐 →ₜ* 𝓐 :=
  ProCGroups.Abelian.TopologicalAbelianization.lift
    ((freeProPMetabelianAbelianProjection p sourceData hbasis).comp
      (η.comp (continuousToMaxSolvQuot sourceData.carrier 2)))

/-- Naturality of the actual abelian projection for the induced endomorphism. -/
theorem freeProPMetabelianAbelianMap_projection (η : 𝓜 →ₜ* 𝓜) (g : 𝓜) :
    freeProPMetabelianAbelianMap p sourceData hbasis η
        (freeProPMetabelianAbelianProjection p sourceData hbasis g) =
      freeProPMetabelianAbelianProjection p sourceData hbasis (η g) := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (topDerivedTop sourceData.carrier 2) g
  rfl

/-- The coefficient action is the actual completed group-algebra map. -/
def freeProPMetabelianCoefficientMap (η : 𝓜 →ₜ* 𝓜) : Λ →+* Λ :=
  zcCompletedGroupAlgebraMap (FiniteGroupClass.pGroup p)
    (FiniteGroupClass.pGroup_fullFormation p).hereditary
    (freeProPMetabelianAbelianMap p sourceData hbasis η)

/-- The induced coefficient map agrees with the actual Fox scalar after applying η. -/
theorem freeProPMetabelianCoefficientMap_scalar (η : 𝓜 →ₜ* 𝓜) (g : 𝓜) :
    freeProPMetabelianCoefficientMap p sourceData hbasis η (s g) = s (η g) := by
  change zcCompletedGroupAlgebraMap (FiniteGroupClass.pGroup p)
    (FiniteGroupClass.pGroup_fullFormation p).hereditary
    (freeProPMetabelianAbelianMap p sourceData hbasis η)
    (zcGroupLike (FiniteGroupClass.pGroup p) 𝓐
      (freeProPMetabelianAbelianProjection p sourceData hbasis g)) = _
  rw [zcCompletedGroupAlgebraMap_groupLike, freeProPMetabelianAbelianMap_projection]
  rfl

/-- The actual finite Fox vector is continuous on the metabelian quotient. -/
theorem continuous_freeProPMetabelianFoxVector : Continuous D := by
  let : TotallyDisconnectedSpace 𝓐 :=
    ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
      (Subgroup.closedCommutator sourceData.carrier)
      (Subgroup.isClosed_closedCommutator sourceData.carrier)
  let ψ := ProCGroups.Abelian.TopologicalAbelianization.mkₜ sourceData.carrier
  let hψ := ProCGroups.Abelian.TopologicalAbelianization.surjective_mk sourceData.carrier
  apply (QuotientGroup.isQuotientMap_mk (topDerivedTop sourceData.carrier 2)).continuous_iff.mpr
  change Continuous (fun g : sourceData.carrier =>
    freeProCChosenULift_sepCoordinateMap (FiniteGroupClass.pGroup_fullFormation p)
      sourceData hbasis ψ hψ
      (zcSeparatedUniversalDifferential (FiniteGroupClass.pGroup p) ψ.toMonoidHom g))
  simp only [freeProCChosenULift_sepCoordinateMap_universal]
  exact continuous_freeProCZCCompletedFoxDerivativeVectorViaClosedGenerated
    (ULift.{u} (Fin r)) 𝓐
    (freeProCChosenULiftFamilyOfBasisCard_isEpimorphicallyFree sourceData hbasis)
    (fun i => ψ (freeProCChosenULiftFamilyOfBasisCard sourceData hbasis i))
    (freeProCClosedGeneratedTarget_proC_of_surjective
      (hC := FiniteGroupClass.pGroup_fullFormation p) sourceData hbasis ψ hψ)
    (freeProCZCFoxSemiClosedGenGenerator_convergesToOneAlongOpenSubgroups_of_finite
      (fun i => ψ (freeProCChosenULiftFamilyOfBasisCard sourceData hbasis i)))

/-- The Jacobian action includes the actual substitution of all coefficient coordinates. -/
def freeProPMetabelianFoxAction (η : 𝓜 →ₜ* 𝓜) :
    (ULift.{u} (Fin r) → Λ) →ₛₗ[freeProPMetabelianCoefficientMap p sourceData hbasis η]
      (ULift.{u} (Fin r) → Λ) where
  toFun v j := ∑ i : ULift.{u} (Fin r),
    freeProPMetabelianCoefficientMap p sourceData hbasis η (v i) *
      D (η (toMaxSolvQuot sourceData.carrier 2
        (freeProCChosenULiftFamilyOfBasisCard sourceData hbasis i))) j
  map_add' v w := by
    funext j
    simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  map_smul' a v := by
    funext j
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, Finset.mul_sum]

/-- Evaluation of the actual semilinear action, without unfolding its structures. -/
theorem freeProPMetabelianFoxAction_apply (η : 𝓜 →ₜ* 𝓜)
    (v : ULift.{u} (Fin r) → Λ) (j : ULift.{u} (Fin r)) :
    freeProPMetabelianFoxAction p sourceData hbasis η v j =
      ∑ i : ULift.{u} (Fin r),
        freeProPMetabelianCoefficientMap p sourceData hbasis η (v i) *
          D (η (toMaxSolvQuot sourceData.carrier 2
            (freeProCChosenULiftFamilyOfBasisCard sourceData hbasis i))) j := rfl

/-- The action sends a standard basis vector to the actual vector of the image generator. -/
theorem freeProPMetabelianFoxAction_basis (η : 𝓜 →ₜ* 𝓜) (i : ULift.{u} (Fin r)) :
    freeProPMetabelianFoxAction p sourceData hbasis η (Pi.single i (1 : Λ)) =
      D (η (toMaxSolvQuot sourceData.carrier 2
        (freeProCChosenULiftFamilyOfBasisCard sourceData hbasis i))) := by
  funext j
  rw [freeProPMetabelianFoxAction_apply, Finset.sum_eq_single i]
  · rw [Pi.single_eq_same, map_one, one_mul]
  · intro k _ hki
    rw [Pi.single_eq_of_ne hki, map_zero, zero_mul]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

/-- The actual semilinear Jacobian acts continuously on coefficient vectors. -/
theorem continuous_freeProPMetabelianFoxAction (η : 𝓜 →ₜ* 𝓜) :
    Continuous (freeProPMetabelianFoxAction p sourceData hbasis η) := by
  apply continuous_pi
  intro j
  simp only [freeProPMetabelianFoxAction_apply]
  exact continuous_finsetSum Finset.univ fun i _ =>
    ((continuous_zcCompletedGroupAlgebraMap (FiniteGroupClass.pGroup p)
      (FiniteGroupClass.pGroup_fullFormation p).hereditary
      (freeProPMetabelianAbelianMap p sourceData hbasis η)).comp (continuous_apply i)).mul
        continuous_const

/-- The Fox chain rule for every continuous endomorphism of the actual free pro-p
metabelian group. The Jacobian and coefficient substitution are constructed above. -/
theorem freeProPMetabelianFoxAction_vector (η : 𝓜 →ₜ* 𝓜) (g : 𝓜) :
    freeProPMetabelianFoxAction p sourceData hbasis η (D g) = D (η g) := by
  let L := freeProPMetabelianFoxAction p sourceData hbasis η
  let α : ScalarCrossedHom
      ((freeProPMetabelianFoxScalar p sourceData hbasis).comp η.toMonoidHom)
      (ULift.{u} (Fin r) → Λ) :=
    { toFun g := L (D g)
      map_mul' a b := by
        rw [ScalarCrossedHom.map_mul, map_add, L.map_smulₛₗ,
          freeProPMetabelianCoefficientMap_scalar]
        rfl }
  let β : ScalarCrossedHom
      ((freeProPMetabelianFoxScalar p sourceData hbasis).comp η.toMonoidHom)
      (ULift.{u} (Fin r) → Λ) :=
    { toFun g := D (η g)
      map_mul' a b := by
        rw [map_mul, ScalarCrossedHom.map_mul]
        rfl }
  have hgen := freeProCChosenULiftFamilyOfBasisCard_image_generates_of_surjective
    sourceData hbasis (continuousToMaxSolvQuot sourceData.carrier 2)
    (continuousToMaxSolvQuot_surjective sourceData.carrier 2)
  have heq : α = β := CrossedHom.ext_of_topologicallyGenerates hgen α β
    ((continuous_freeProPMetabelianFoxAction p sourceData hbasis η).comp
      (continuous_freeProPMetabelianFoxVector p sourceData hbasis))
    ((continuous_freeProPMetabelianFoxVector p sourceData hbasis).comp η.continuous) (by
      rintro _ ⟨i, rfl⟩
      change L (D (toMaxSolvQuot sourceData.carrier 2
        (freeProCChosenULiftFamilyOfBasisCard sourceData hbasis i))) = _
      rw [freeProPMetabelianFoxVector_generator, freeProPMetabelianFoxAction_basis]
      rfl)
  exact DFunLike.congr_fun heq g

end CrowellExactSequence
