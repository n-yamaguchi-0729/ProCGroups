/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.ProPChosenCoordinateInjectivity
public import Nyll.ProCGroups.FoxDifferential.ProPFoxReduction
public import Nyll.ProCGroups.CrowellExactSequence.Applications.MetabelianCenter

/-!
# The actual centralizer of a free pro-p metabelian generator

Commutation with a chosen generator forces all other Fox coordinates to vanish. Augmentation
therefore restricts the actual abelian coordinates to that generator. The existing faithful
Fox centralizer criterion then identifies the original element with the corresponding actual
p-adic power.
-/

@[expose] public section

noncomputable section

namespace CrowellExactSequence

open FoxDifferential ProCGroups ProCGroups.ProC ProCGroups.FreeProC ProCGroups.Completion
open ProCGroups.FiniteStepSolvableQuotients

universe u

variable (p : ℕ) [Fact p.Prime]
variable (sourceData : EpimorphicallyFreeProCGroupOnConvergingSetData.{u, u}
  (FiniteGroupClass.pGroup p))
variable {r : ℕ} (hbasis : Cardinal.mk sourceData.basis = r)

local notation "𝓜" => MaxSolvQuot sourceData.carrier 2
local notation "𝓐" => TopologicalAbelianization sourceData.carrier
local notation "Λ" => ZCCompletedGroupAlgebra (FiniteGroupClass.pGroup p) 𝓐
local notation "D" => freeProPMetabelianFoxVector p sourceData hbasis
local notation "s" => freeProPMetabelianFoxScalar p sourceData hbasis
local notation "A" => freeProPMetabelianAbelianProjection p sourceData hbasis
local notation "C" => freeProPChosenAbelianCoordinates p sourceData hbasis

local notation "x" => freeProPChosenMetabelianGenerator p sourceData hbasis

local instance : TotallyDisconnectedSpace 𝓜 :=
  ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
    (topDerivedTop sourceData.carrier 2) (inferInstance : IsClosed
      (topDerivedTop sourceData.carrier 2 : Set sourceData.carrier))

local instance : TotallyDisconnectedSpace 𝓐 :=
  ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
    (Subgroup.closedCommutator sourceData.carrier)
    (Subgroup.isClosed_closedCommutator sourceData.carrier)

/-- Commuting with a basis generator kills every other actual Fox coordinate. -/
theorem freeProPMetabelianFoxVector_zero_of_commute_generator
    (i j : ULift.{u} (Fin r)) (hji : j ≠ i) (g : 𝓜) (hg : Commute g (x i)) :
    D g j = 0 := by
  let : Finite sourceData.basis := freeProPChosenBasis_finite p sourceData hbasis
  let : IsDomain Λ := isDomain_freeProPCompletedGroupAlgebra p sourceData
  have h := congrArg (fun z : 𝓜 => D z j) hg.eq
  simp only [ScalarCrossedHom.map_mul, freeProPChosenMetabelianGenerator,
    freeProPMetabelianFoxVector_generator,
    Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne hji,
    smul_eq_mul, mul_zero, add_zero, zero_add] at h
  have hz : (s (x i) - 1) * D g j = 0 := by
    rw [sub_mul, one_mul]
    exact sub_eq_zero.mpr h.symm
  exact (mul_eq_zero.mp hz).resolve_left
    (sub_ne_zero.mpr (freeProPMetabelianFoxScalar_generator_ne_one p sourceData hbasis i))

/-- Every element centralizing a chosen generator is its actual continuous p-adic power. -/
theorem exists_padicPower_eq_of_commute_freeProPMetabelian_generator
    (i : ULift.{u} (Fin r)) (g : 𝓜) (hg : Commute g (x i)) :
    ∃ c : ℤ_[p], g = padicPowerHom p (freeProPMetabelian_hasOpenNormalBasis p sourceData)
      (x i) (Multiplicative.ofAdd c) := by
  classical
  let : Finite sourceData.basis := freeProPChosenBasis_finite p sourceData hbasis
  let : IsDomain Λ := isDomain_freeProPCompletedGroupAlgebra p sourceData
  let c : ℤ_[p] := (C (A g) i).toAdd
  let power := padicPowerHom p (freeProPMetabelian_hasOpenNormalBasis p sourceData) (x i)
  let e : 𝓜 := power (Multiplicative.ofAdd c)
  have he : Commute e (x i) := by
    have h := (Commute.all (Multiplicative.ofAdd c)
      (Multiplicative.ofAdd (1 : ℤ_[p]))).map power
    have h1 : power (Multiplicative.ofAdd (1 : ℤ_[p])) = x i :=
      padicPowerHom_one p (freeProPMetabelian_hasOpenNormalBasis p sourceData) (x i)
    rw [h1] at h
    exact h
  have heproj : A e =
      padicPowerHom p (freeProPAbelian_hasOpenNormalBasis p sourceData) (A (x i))
        (Multiplicative.ofAdd c) :=
    map_padicPowerHom p (freeProPMetabelian_hasOpenNormalBasis p sourceData)
      (freeProPAbelian_hasOpenNormalBasis p sourceData) A (x i) c
  have hab : A g = A e := by
    have hxcoords : C (A (x i)) = Pi.mulSingle i (Multiplicative.ofAdd (1 : ℤ_[p])) :=
      freeProPChosenAbelianCoordinates_projection_generator p sourceData hbasis i
    apply freeProPChosenAbelianCoordinates_injective p sourceData hbasis
    funext j
    apply Multiplicative.ext
    rw [heproj, freeProPChosenAbelianCoordinates_padicPower, hxcoords]
    by_cases hji : j = i
    · subst j
      rw [Pi.mulSingle_eq_same, toAdd_ofAdd, mul_one]
    · rw [Pi.mulSingle_eq_of_ne hji, toAdd_one, mul_zero]
      have h := proPCompletedAugmentation_FoxVector p sourceData hbasis g j
      rw [freeProPMetabelianFoxVector_zero_of_commute_generator p sourceData hbasis i j hji g hg,
        map_zero] at h
      exact h.symm
  have hs : s g = s e := congrArg (zcGroupLike (FiniteGroupClass.pGroup p) 𝓐) hab
  refine ⟨c, ?_⟩
  exact eq_of_commute_of_scalarCrossedHom_coeff_eq s D
    (freeProPMetabelianFoxVector_faithful p sourceData hbasis) (x i)
    (freeProPMetabelianFoxScalar_generator_ne_one p sourceData hbasis i) hg he hs

end CrowellExactSequence
