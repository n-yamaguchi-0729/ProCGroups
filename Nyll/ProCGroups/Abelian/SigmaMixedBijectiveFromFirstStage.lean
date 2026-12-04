/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.SigmaMixedSpecializationAbelianization
public import Nyll.ProCGroups.Abelian.SpecializationFirstStageResidual
public import Nyll.ProCGroups.Abelian.SigmaMixedMap
public import Nyll.ProCGroups.ProC.MaximalQuotients.ResidualAllPrimes

/-! # Bijectivity of a mixed quotient map from the abelian first stages -/

@[expose] public section

noncomputable section

open ProCGroups ProCGroups.ProC

namespace ProCGroups.Abelian.MixedAbelianProSigma

universe u

variable {G H : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace H] [T2Space H] [TotallyDisconnectedSpace H]

omit [CompactSpace H] [TotallyDisconnectedSpace H] in
private theorem abelianization_map_injective_of_allPrimes
    (f : G →ₜ* H) (hf : Function.Surjective f)
    (hAb : Function.Injective (AbelianProSigmaQuotient.map Set.univ f)) :
    Function.Injective (TopologicalAbelianization.map f) := by
  apply (TopologicalAbelianization.injective_map_iff_ker_le_closedCommutator f hf).2
  intro x hx
  have hq : AbelianProSigmaQuotient.mk Set.univ G x = 1 := by
    apply hAb
    rw [AbelianProSigmaQuotient.map_apply_mk, show f x = 1 from hx, map_one, map_one]
  let A := TopologicalAbelianization G
  let : TotallyDisconnectedSpace A :=
    totallyDisconnectedSpace_quotient_closedNormal
      (Subgroup.closedCommutator G) (Subgroup.isClosed_closedCommutator G)
  have hR : proCResidualCore (FiniteGroupClass.sigmaGroup Set.univ) A = ⊥ :=
    proCResidualCore_sigma_eq_bot_of_contains_primes Set.univ (fun _ _ => Set.mem_univ _)
  have ha : TopologicalAbelianization.mk G x ∈
      proCResidualCore (FiniteGroupClass.sigmaGroup Set.univ) A :=
    (QuotientGroup.eq_one_iff _).mp hq
  rw [hR] at ha
  exact TopologicalAbelianization.mk_eq_one_iff.mp (Subgroup.mem_bot.mp ha)

/-- A surjection inducing an injection on full abelianizations and killing
only the abelian pro-Sigma residual on every abelian first-stage cover
induces a bijection on mixed quotients. -/
theorem bijective_mixed_map_of_firstStageAbelianResidual
    (sigma : Set ℕ) (f : G →ₜ* H) (hf : Function.Surjective f)
    (hAb : Function.Injective (AbelianProSigmaQuotient.map Set.univ f))
    (hStage : ∀ U : OpenNormalSubgroup H, Subgroup.closedCommutator H ≤ U.toSubgroup →
      (ContinuousMonoidHom.restrictPreimage f U.toSubgroup).ker ≤
        AbelianProSigmaQuotient.kernel sigma (U.toSubgroup.comap f.toMonoidHom)) :
    Function.Bijective (map sigma f) := by
  let D := Quotient (G := G) sigma
  let E := Quotient (G := H) sigma
  let a := map sigma f
  have ha : Function.Surjective a := by
    intro q
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (kernel sigma H) q
    obtain ⟨x, rfl⟩ := hf y
    exact ⟨mk sigma x, map_apply_mk sigma f x⟩
  have hsq : a.comp (mk sigma) = (mk sigma).comp f :=
    ContinuousMonoidHom.ext fun x => map_apply_mk sigma f x
  have hsqAb : (TopologicalAbelianization.map a).comp
      (TopologicalAbelianization.map (mk sigma)) =
      (TopologicalAbelianization.map (mk sigma)).comp (TopologicalAbelianization.map f) :=
    (TopologicalAbelianization.map_comp _ _).symm.trans
      ((congrArg TopologicalAbelianization.map hsq).trans (TopologicalAbelianization.map_comp _ _))
  have hmG : Function.Bijective (TopologicalAbelianization.map
      (mk (G := G) sigma)) := abelianizationMap_mixedQuotient_bijective sigma
  have hmH : Function.Bijective (TopologicalAbelianization.map
      (mk (G := H) sigma)) := abelianizationMap_mixedQuotient_bijective sigma
  have hInj : Function.Injective (TopologicalAbelianization.map a) := by
    intro z w h
    obtain ⟨x, rfl⟩ := hmG.2 z
    obtain ⟨y, rfl⟩ := hmG.2 w
    exact congrArg (TopologicalAbelianization.map (mk sigma))
      (abelianization_map_injective_of_allPrimes f hf hAb (hmH.1
        ((DFunLike.congr_fun hsqAb x).symm.trans (h.trans (DFunLike.congr_fun hsqAb y)))))
  let : TotallyDisconnectedSpace D :=
    totallyDisconnectedSpace_quotient_closedNormal (kernel sigma G) (kernel_isClosed sigma)
  let : TotallyDisconnectedSpace E :=
    totallyDisconnectedSpace_quotient_closedNormal (kernel sigma H) (kernel_isClosed sigma)
  have hfct := finiteSpecializationFactorCriterion_of_firstStageAbelianResidual
    sigma f hf hStage a hsq
  refine ⟨(MonoidHom.ker_eq_bot_iff a.toMonoidHom).mp (le_antisymm ?_ bot_le), ha⟩
  intro x hx
  apply Subgroup.mem_bot.mpr
  apply ProfiniteGrp.eq_one_of_mem_all_openNormalSubgroups
  intro U
  have hU : (TopologicalAbelianization.map a).ker ≤
      (TopologicalAbelianization.map U.quotientProj).ker := by
    rw [(MonoidHom.ker_eq_bot_iff _).mpr hInj]
    exact bot_le
  obtain ⟨v, hv⟩ := (hfct _ U.quotientProj U.quotientProj_surjective).mpr hU
  apply OpenNormalSubgroup.quotientProj_eq_one_iff.mp
  exact (DFunLike.congr_fun hv x).symm.trans
    ((congrArg v (show a x = 1 from hx)).trans (map_one v))

end ProCGroups.Abelian.MixedAbelianProSigma
