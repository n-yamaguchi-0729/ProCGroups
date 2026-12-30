/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.FullMetabelianDerivedKernel
public import Nyll.ProCGroups.FreeProC.FinitelyGenerated
public import Nyll.ProCGroups.FreeProC.ProfiniteAbelianCoordinates
public import Nyll.ProCGroups.CrowellExactSequence.Profinite.RankTwoDerivedBasis

/-! # Coordinates of the derived kernel of the rank-two free profinite metabelian group -/

@[expose] public section

noncomputable section

open FoxDifferential
open ProCGroups ProCGroups.ProC ProCGroups.FreeProC ProCGroups.Abelian ProCGroups.Completion
open CrowellExactSequence
open scoped commutatorElement

namespace ProCGroups.FreeProC

universe u

local notation "C" => FiniteGroupClass.allFinite
local notation "i₀" => (ULift.up (0 : Fin 2))
local notation "i₁" => (ULift.up (1 : Fin 2))

variable (D : EpimorphicallyFreeProCGroupOnConvergingSetData.{u, u} C)
variable (hr : Cardinal.mk D.basis = 2)

local notation "F" => D.carrier
local notation "H" => TopologicalAbelianization F
local notation "M" => FullMetabelianQuotient F
local notation "A" => ZCCompletedGroupAlgebra C H
local notation "p" => fullMetabelianAbelianProjection F
local notation "q" => fullMetabelianMk F
local notation "ψ" => TopologicalAbelianization.mkₜ F
local notation "μ" => freeProCChosenULiftFamilyOfBasisCard D hr

/-- A chosen finite rank basis of a free profinite group has the full free universal property. -/
theorem isFreeProfiniteChosenFamilyOfBasisCard
    {r : ℕ} (h : Cardinal.mk D.basis = r) :
    IsFreeProCGroup («C» := C) (freeProCChosenULiftFamilyOfBasisCard D h) := by
  let : Fact ((C : FiniteGroupClass.{u}).Variety) :=
    ⟨⟨FiniteGroupClass.allFinite_subgroupClosed, FiniteGroupClass.allFinite_quotientClosed,
      FiniteGroupClass.allFinite_formation.finiteProductClosed⟩⟩
  let : Fact ((C : FiniteGroupClass.{u}).IsomClosed) := ⟨FiniteGroupClass.allFinite_isomClosed⟩
  exact (freeProCChosenULiftFamilyOfBasisCard_isEpimorphicallyFree D h).isFreeProCGroup_of_finite C

/-- On the actual metabelian quotient, the closed commutator kernel has full completed group
algebra coordinates normalized by the commutator of the chosen two generators. -/
theorem exists_rankTwoMetabelianDerivedBasis :
    ∃ E : Additive (p).toMonoidHom.ker ≃+ A, Continuous E ∧ Continuous E.symm ∧
      (∀ k : (p).toMonoidHom.ker, (k : M) = ⁅q (μ i₀), q (μ i₁)⁆ →
        E (Additive.ofMul k) = 1) ∧
      ∀ (g : M) (k : (p).toMonoidHom.ker),
        E (Additive.ofMul (MulAut.conjNormal g k)) =
          zcGroupLike C H (p g) * E (Additive.ofMul k) := by
  let : TotallyDisconnectedSpace H := totallyDisconnectedSpace_quotient_closedNormal
    (Subgroup.closedCommutator F) (Subgroup.isClosed_closedCommutator F)
  let hμ := isFreeProfiniteChosenFamilyOfBasisCard D hr
  obtain ⟨e, he⟩ := exists_freeProfiniteAbelianizationCoordinates hμ
  obtain ⟨E, hE, hE', hγ, hconj⟩ :=
    exists_profiniteRankTwoDerivedBasis D hr ψ (TopologicalAbelianization.surjective_mk F) e he
  obtain ⟨eK, heK⟩ := exists_fullMetabelianDerivedKernelEquiv_of_abelianization F
  let U := (MulEquiv.toAdditive eK.toMulEquiv).symm.trans E
  have hU : Continuous U := hE.comp eK.symm.continuous
  have hU' : Continuous U.symm := eK.continuous.comp hE'
  have hrep (k : ProfiniteKernelSubgroup ψ) :
      U (Additive.ofMul (eK (TopologicalAbelianization.mk _ k))) =
        E (Additive.ofMul (TopologicalAbelianization.mk _ k)) := by
    change E (Additive.ofMul (eK.symm (eK (TopologicalAbelianization.mk _ k)))) = _
    rw [eK.symm_apply_apply]
  refine ⟨U, hU, hU', ?_, ?_⟩
  · intro k hk
    let t : ProfiniteKernelSubgroup ψ := ⟨⁅μ i₀, μ i₁⁆, by
      change ψ ⁅μ i₀, μ i₁⁆ = 1
      rw [map_commutatorElement]
      exact (Commute.all _ _).commutator_eq⟩
    have ht : eK (TopologicalAbelianization.mk _ t) = k := by
      apply Subtype.ext
      rw [heK t, hk]
      exact map_commutatorElement (q).toMonoidHom (μ i₀) (μ i₁)
    rw [← ht, hrep t]
    exact hγ t rfl
  · intro g k
    obtain ⟨g₀, rfl⟩ := QuotientGroup.mk'_surjective
      (MixedAbelianProSigma.kernel Set.univ F) g
    obtain ⟨k₀, rfl⟩ := eK.surjective k
    obtain ⟨k, rfl⟩ := TopologicalAbelianization.surjective_mk (ProfiniteKernelSubgroup ψ) k₀
    have hκ : MulAut.conjNormal (q g₀) (eK (TopologicalAbelianization.mk _ k)) =
        eK (TopologicalAbelianization.mk _ (MulAut.conjNormal g₀ k)) := by
      apply Subtype.ext
      change q g₀ * (eK (TopologicalAbelianization.mk _ k) : M) * (q g₀)⁻¹ =
        (eK (TopologicalAbelianization.mk _ (MulAut.conjNormal g₀ k)) : M)
      rw [heK k, heK (MulAut.conjNormal g₀ k)]
      change q g₀ * q k * (q g₀)⁻¹ = q (g₀ * k * g₀⁻¹)
      rw [map_mul, map_mul, map_inv]
    change U (Additive.ofMul (MulAut.conjNormal (q g₀) (eK (TopologicalAbelianization.mk _ k)))) =
      zcGroupLike C H (ψ g₀) * U (Additive.ofMul (eK (TopologicalAbelianization.mk _ k)))
    rw [hκ, hrep, hrep]
    exact hconj g₀ k

end ProCGroups.FreeProC
