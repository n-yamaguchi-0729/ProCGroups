/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.SigmaExactSequence
public import Nyll.ProCGroups.ProC.Kernels

/-! # The kernel of the abelian projection of the full metabelian group -/

@[expose] public section

noncomputable section

namespace ProCGroups.Abelian

open ProCGroups.ProC

universe u

variable (F : Type u) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]

/-- Retaining all primes in the mixed quotient gives its full metabelian group. -/
abbrev FullMetabelianQuotient := MixedAbelianProSigma.Quotient (G := F) Set.univ

private theorem exists_quotientEquivOfEq
    {G : Type u} [Group G] [TopologicalSpace G] (S T : Subgroup G)
    [S.Normal] [T.Normal] (h : S = T) :
    ∃ e : (G ⧸ S) ≃ₜ* (G ⧸ T), ∀ g : G, e (QuotientGroup.mk g) = QuotientGroup.mk g := by
  subst T
  exact ⟨ContinuousMulEquiv.refl _, fun _ => rfl⟩

/-- The two full metabelian quotient presentations agree on every original element. -/
theorem exists_fullMetabelianQuotientEquivMaxSolv :
    ∃ e : FullMetabelianQuotient F ≃ₜ* FiniteStepSolvableQuotients.MaxSolvQuot F 2,
      ∀ g : F, e (MixedAbelianProSigma.mk Set.univ g) =
        FiniteStepSolvableQuotients.toMaxSolvQuot F 2 g := by
  exact exists_quotientEquivOfEq _ _
    (MixedAbelianProSigma.kernel_univ_eq_secondDerived (G := F))

/-- The actual abelian label from the full metabelian quotient. -/
abbrev fullMetabelianAbelianProjection :
    FullMetabelianQuotient F →ₜ* TopologicalAbelianization F :=
  MixedAbelianProSigma.toAbelianization Set.univ

/-- The projection to the full metabelian quotient. -/
abbrev fullMetabelianMk : F →ₜ* FullMetabelianQuotient F :=
  MixedAbelianProSigma.mk Set.univ

/-- An equality of subgroups identifies their continuous group structures. -/
def continuousSubgroupCongr {G : Type u} [Group G] [TopologicalSpace G]
    {S T : Subgroup G} (h : S = T) : S ≃ₜ* T := by
  subst T
  exact ContinuousMulEquiv.refl _

private theorem continuousSubgroupCongr_val {G : Type u} [Group G] [TopologicalSpace G]
    {S T : Subgroup G} (h : S = T) (x : S) :
    (continuousSubgroupCongr h x : G) = x := by
  subst T
  rfl

/-- The all-prime residual core of a profinite topological abelianization is trivial. -/
theorem fullAbelianProSigmaResidual_eq_bot :
    proCResidualCore (FiniteGroupClass.sigmaGroup Set.univ) (TopologicalAbelianization F) = ⊥ := by
  let A := TopologicalAbelianization F
  let : TotallyDisconnectedSpace A := totallyDisconnectedSpace_quotient_closedNormal
    (Subgroup.closedCommutator F) (Subgroup.isClosed_closedCommutator F)
  have hA : HasOpenNormalBasisInClass (FiniteGroupClass.sigmaGroup Set.univ) A :=
    hasOpenNormalBasisInClass_allFinite.mono (fun hQ =>
      ⟨hQ, fun q _ hq => (hq (Set.mem_univ q)).elim⟩)
  refine le_antisymm ?_ bot_le
  exact proCResidualCore_le_ker_of_continuousMonoidHom_to_proC
    (FiniteGroupClass.sigmaGroup_fullFormation Set.univ).hereditary
    (ContinuousMonoidHom.id A) hA

/-- The all-prime abelian quotient equals the full topological abelianization. -/
def topologicalAbelianizationAllPrimesEquiv :
    TopologicalAbelianization F ≃ₜ* AbelianProSigmaQuotient Set.univ F := by
  let A := TopologicalAbelianization F
  let R := proCResidualCore (FiniteGroupClass.sigmaGroup Set.univ) A
  let f : A →ₜ* A ⧸ R := ⟨QuotientGroup.mk' R, QuotientGroup.continuous_mk⟩
  refine ContinuousMulEquiv.ofBijectiveCompactToT2 f.toMonoidHom f.continuous ⟨?_, ?_⟩
  · apply f.toMonoidHom.ker_eq_bot_iff.mp
    exact (QuotientGroup.ker_mk' R).trans (fullAbelianProSigmaResidual_eq_bot F)
  · exact QuotientGroup.mk'_surjective R

/-- The all-prime abelian comparison retains each original representative. -/
theorem topologicalAbelianizationAllPrimesEquiv_apply_mk (g : F) :
    topologicalAbelianizationAllPrimesEquiv F (TopologicalAbelianization.mk F g) =
      AbelianProSigmaQuotient.mk Set.univ F g := rfl

/-- The topological abelianization of the original derived group is the kernel of the
abelian projection of the full metabelian quotient. -/
def fullMetabelianDerivedKernelEquiv :
    TopologicalAbelianization (Subgroup.closedCommutator F) ≃ₜ*
      (fullMetabelianAbelianProjection F).toMonoidHom.ker := by
  let D := Subgroup.closedCommutator F
  let : CompactSpace D :=
    (Subgroup.isClosed_closedCommutator F).isClosedEmbedding_subtypeVal.compactSpace
  let : TotallyDisconnectedSpace D := inferInstance
  exact (topologicalAbelianizationAllPrimesEquiv D).trans
    ((MixedAbelianProSigma.derivedAbelianEquiv Set.univ).trans
      (continuousSubgroupCongr (MixedAbelianProSigma.ker_toAbelianization (G := F) Set.univ).symm))

/-- On each original derived element the equivalence evaluates at its literal image. -/
theorem fullMetabelianDerivedKernelEquiv_apply_mk (k : Subgroup.closedCommutator F) :
    (fullMetabelianDerivedKernelEquiv F (TopologicalAbelianization.mk _ k) :
      FullMetabelianQuotient F) = fullMetabelianMk F k := by
  let : CompactSpace (Subgroup.closedCommutator F) :=
    (Subgroup.isClosed_closedCommutator F).isClosedEmbedding_subtypeVal.compactSpace
  change (continuousSubgroupCongr
    (MixedAbelianProSigma.ker_toAbelianization (G := F) Set.univ).symm
    (MixedAbelianProSigma.derivedAbelianEquiv Set.univ
    (topologicalAbelianizationAllPrimesEquiv
      (Subgroup.closedCommutator F) (TopologicalAbelianization.mk _ k))) :
    FullMetabelianQuotient F) = _
  rw [continuousSubgroupCongr_val, topologicalAbelianizationAllPrimesEquiv_apply_mk,
    MixedAbelianProSigma.derivedAbelianEquiv_apply_mk]
  rfl

/-- The kernel model written directly using the kernel of the full abelianization homomorphism. -/
theorem exists_fullMetabelianDerivedKernelEquiv_of_abelianization :
    ∃ e : ProfiniteKernelAbelianization (TopologicalAbelianization.mkₜ F) ≃ₜ*
        (fullMetabelianAbelianProjection F).toMonoidHom.ker,
      ∀ k : ProfiniteKernelSubgroup (TopologicalAbelianization.mkₜ F),
        (e (TopologicalAbelianization.mk _ k) : FullMetabelianQuotient F) =
          fullMetabelianMk F k := by
  change ∃ e : TopologicalAbelianization (TopologicalAbelianization.mk F).ker ≃ₜ*
      (fullMetabelianAbelianProjection F).toMonoidHom.ker,
    ∀ k : (TopologicalAbelianization.mk F).ker,
      (e (TopologicalAbelianization.mk _ k) : FullMetabelianQuotient F) =
        fullMetabelianMk F k
  rw [TopologicalAbelianization.ker_mk]
  exact ⟨fullMetabelianDerivedKernelEquiv F, fullMetabelianDerivedKernelEquiv_apply_mk F⟩

end ProCGroups.Abelian
