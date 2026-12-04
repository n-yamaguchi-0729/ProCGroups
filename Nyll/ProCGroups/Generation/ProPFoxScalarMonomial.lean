/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FoxDifferential.ProPFoxReduction

/-!
# Actual Fox scalars are p-adic monomials

The scalar character is identified with the monomial in its original abelian coordinates.
Every such monomial is realized by an actual group element, using p-adic linear combinations
in the abelian quotient and surjectivity of the actual metabelian projection.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.Generation

/-- Topological generators determine continuous homomorphisms into arbitrary Hausdorff monoids. -/
theorem continuousMonoidHom_ext_of_topologicallyGenerates_monoid
    {G M : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Monoid M] [TopologicalSpace M] [T2Space M]
    {S : Set G} (hS : TopologicallyGenerates S) (f g : G →ₜ* M)
    (hfg : ∀ x ∈ S, f x = g x) : f = g := by
  let K := f.toMonoidHom.eqLocus g.toMonoidHom
  have hclosed : IsClosed (K : Set G) := isClosed_eq f.continuous g.continuous
  have hsub : Subgroup.closure S ≤ K := (Subgroup.closure_le K).mpr hfg
  have htop : (⊤ : Subgroup G) ≤ K := by
    have h := Subgroup.topologicalClosure_minimal _ hsub hclosed
    rw [hS] at h
    exact h
  exact ContinuousMonoidHom.ext fun x => htop (Subgroup.mem_top x)

end ProCGroups.Generation

namespace ProCGroups.FreeProC

universe u

/-- Standard p-adic vectors have their specified value at their original index. -/
theorem padicBasisVector_apply_same (p : ℕ) [Fact p.Prime] {I : Type u} (i : I) :
    padicBasisVector p i i = ULift.up (Multiplicative.ofAdd (1 : ℤ_[p])) := by
  classical
  exact Pi.mulSingle_eq_same i _

/-- Standard p-adic vectors are trivial away from their original index. -/
theorem padicBasisVector_apply_ne (p : ℕ) [Fact p.Prime] {I : Type u}
    (i j : I) (hji : j ≠ i) : padicBasisVector p i j = 1 := by
  classical
  exact Pi.mulSingle_eq_of_ne hji _

end ProCGroups.FreeProC

namespace CrowellExactSequence

open FoxDifferential ProCGroups ProCGroups.ProC ProCGroups.FreeProC ProCGroups.Completion
open ProCGroups.FiniteStepSolvableQuotients
open MvPowerSeries.WithPiTopology

universe u

variable (p : ℕ) [Fact p.Prime]
variable (sourceData : EpimorphicallyFreeProCGroupOnConvergingSetData.{u, u}
  (FiniteGroupClass.pGroup p))
variable {r : ℕ} (hbasis : Cardinal.mk sourceData.basis = r)

local notation "𝓜" => MaxSolvQuot sourceData.carrier 2
local notation "𝓐" => TopologicalAbelianization sourceData.carrier

/-- The original chosen abelian coordinates, retaining the universe lift of the monomial API. -/
def freeProPChosenAbelianCoordinatesLifted :
    𝓐 →ₜ* (ULift.{u} (Fin r) → ULift.{u} (Multiplicative ℤ_[p])) where
  toFun a i := ULift.up (freeProPChosenAbelianCoordinates p sourceData hbasis a i)
  map_one' := by
    funext i
    simp only [map_one, Pi.one_apply]
    rfl
  map_mul' a b := by
    funext i
    simp only [map_mul, Pi.mul_apply]
    rfl
  continuous_toFun := continuous_pi fun i => continuous_uliftUp.comp
    ((continuous_apply i).comp (freeProPChosenAbelianCoordinates p sourceData hbasis).continuous)

/-- The actual chosen abelian generators have their original lifted standard coordinates. -/
theorem freeProPChosenAbelianCoordinatesLifted_projection_generator (i : ULift.{u} (Fin r)) :
    freeProPChosenAbelianCoordinatesLifted p sourceData hbasis
      (freeProPMetabelianAbelianProjection p sourceData hbasis
        (toMaxSolvQuot sourceData.carrier 2
          (freeProCChosenULiftFamilyOfBasisCard sourceData hbasis i))) =
      padicBasisVector p i := by
  classical
  change (fun j => ULift.up (freeProPChosenAbelianCoordinates p sourceData hbasis
    (freeProPMetabelianAbelianProjection p sourceData hbasis
      (toMaxSolvQuot sourceData.carrier 2
        (freeProCChosenULiftFamilyOfBasisCard sourceData hbasis i))) j)) = _
  rw [freeProPChosenAbelianCoordinates_projection_generator]
  funext j
  by_cases hji : j = i
  · subst j
    rw [padicBasisVector_apply_same, Pi.mulSingle_eq_same]
  · rw [padicBasisVector_apply_ne p i j hji, Pi.mulSingle_eq_of_ne hji]
    rfl

/-- The actual Fox scalar has precisely the monomial prescribed by the abelian coordinates. -/
theorem freeProPMetabelianPowerSeriesScalar_eq_monomial (g : 𝓜) :
    (freeProPChosenCompletedPowerSeriesEquiv p sourceData hbasis).symm
      (freeProPMetabelianFoxScalar p sourceData hbasis g) =
      padicMonomial p (freeProPChosenAbelianCoordinatesLifted p sourceData hbasis
        (freeProPMetabelianAbelianProjection p sourceData hbasis g)) := by
  let f : 𝓜 →ₜ* MvPowerSeries (ULift.{u} (Fin r)) ℤ_[p] :=
    { toMonoidHom :=
        (freeProPChosenCompletedPowerSeriesEquiv p sourceData hbasis).symm.toMonoidHom.comp
        (freeProPMetabelianFoxScalar p sourceData hbasis)
      continuous_toFun :=
        (continuous_freeProPChosenCompletedPowerSeriesEquiv_symm p sourceData hbasis).comp
          ((continuous_zcGroupLike (C := FiniteGroupClass.pGroup p) (G := 𝓐)).comp
            (freeProPMetabelianAbelianProjection p sourceData hbasis).continuous) }
  let k := (padicMonomial p).comp
    ((freeProPChosenAbelianCoordinatesLifted p sourceData hbasis).comp
      (freeProPMetabelianAbelianProjection p sourceData hbasis))
  have heq : f = k := Generation.continuousMonoidHom_ext_of_topologicallyGenerates_monoid
    (freeProCChosenULiftFamilyOfBasisCard_image_generates_of_surjective sourceData hbasis
      (continuousToMaxSolvQuot sourceData.carrier 2)
      (continuousToMaxSolvQuot_surjective sourceData.carrier 2)) f k (by
      rintro _ ⟨i, rfl⟩
      change (freeProPChosenCompletedPowerSeriesEquiv p sourceData hbasis).symm
        (freeProPMetabelianFoxScalar p sourceData hbasis
          (toMaxSolvQuot sourceData.carrier 2
            (freeProCChosenULiftFamilyOfBasisCard sourceData hbasis i))) =
        padicMonomial p (freeProPChosenAbelianCoordinatesLifted p sourceData hbasis
          (freeProPMetabelianAbelianProjection p sourceData hbasis
            (toMaxSolvQuot sourceData.carrier 2
              (freeProCChosenULiftFamilyOfBasisCard sourceData hbasis i))))
      rw [freeProPChosenPowerSeriesInverse_generator,
        freeProPChosenAbelianCoordinatesLifted_projection_generator, padicMonomial_basis])
  exact DFunLike.congr_fun heq g

/-- The reduced actual scalar is an actual monomial with its distinguished exponent removed. -/
theorem freeProPMetabelianReducedScalar_eq_monomial (i₀ : ULift.{u} (Fin r)) (g : 𝓜) :
    freeProPMetabelianReducedScalar p sourceData hbasis i₀ g =
      padicMonomial p (fun j => if j = i₀ then 1 else
        freeProPChosenAbelianCoordinatesLifted p sourceData hbasis
          (freeProPMetabelianAbelianProjection p sourceData hbasis g) j) := by
  rw [freeProPMetabelianReducedScalar_apply, freeProPMetabelianPowerSeriesScalar_eq_monomial,
    eraseVariable_padicMonomial]

local instance : TotallyDisconnectedSpace 𝓐 :=
  ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
    (Subgroup.closedCommutator sourceData.carrier)
    (Subgroup.isClosed_closedCommutator sourceData.carrier)

/-- Every tuple of chosen p-adic coordinates is realized by the actual abelian quotient. -/
theorem freeProPChosenAbelianCoordinatesLifted_surjective :
    Function.Surjective (freeProPChosenAbelianCoordinatesLifted p sourceData hbasis) := by
  let basis := fun i : ULift.{u} (Fin r) =>
    freeProPMetabelianAbelianProjection p sourceData hbasis
      (toMaxSolvQuot sourceData.carrier 2
        (freeProCChosenULiftFamilyOfBasisCard sourceData hbasis i))
  let sectionMap := padicLinearCombination p (freeProPAbelian_hasOpenNormalBasis p sourceData) basis
  have heq : (freeProPChosenAbelianCoordinatesLifted p sourceData hbasis).comp sectionMap =
      ContinuousMonoidHom.id (ULift.{u} (Fin r) → ULift.{u} (Multiplicative ℤ_[p])) := by
    apply padicCoordinates_hom_ext p
    intro i
    change freeProPChosenAbelianCoordinatesLifted p sourceData hbasis
      (padicLinearCombination p (freeProPAbelian_hasOpenNormalBasis p sourceData) basis
        (padicBasisVector p i)) = padicBasisVector p i
    rw [padicLinearCombination_basis]
    exact freeProPChosenAbelianCoordinatesLifted_projection_generator p sourceData hbasis i
  intro a
  exact ⟨sectionMap a, DFunLike.congr_fun heq a⟩

/-- The projection used by the actual Fox scalar is onto the original abelianization. -/
theorem freeProPMetabelianAbelianProjection_surjective :
    Function.Surjective (freeProPMetabelianAbelianProjection p sourceData hbasis) := by
  intro a
  obtain ⟨g, hg⟩ := Abelian.TopologicalAbelianization.surjective_mk sourceData.carrier a
  exact ⟨toMaxSolvQuot sourceData.carrier 2 g, hg⟩

/-- Every actual p-adic monomial is the scalar of an actual metabelian group element. -/
theorem exists_freeProPMetabelianPowerSeriesScalar_eq_monomial
    (a : ULift.{u} (Fin r) → ULift.{u} (Multiplicative ℤ_[p])) :
    ∃ g : 𝓜, (freeProPChosenCompletedPowerSeriesEquiv p sourceData hbasis).symm
      (freeProPMetabelianFoxScalar p sourceData hbasis g) = padicMonomial p a := by
  obtain ⟨b, hb⟩ := freeProPChosenAbelianCoordinatesLifted_surjective p sourceData hbasis a
  obtain ⟨g, hg⟩ := freeProPMetabelianAbelianProjection_surjective p sourceData hbasis b
  refine ⟨g, ?_⟩
  rw [freeProPMetabelianPowerSeriesScalar_eq_monomial, hg, hb]

end CrowellExactSequence
