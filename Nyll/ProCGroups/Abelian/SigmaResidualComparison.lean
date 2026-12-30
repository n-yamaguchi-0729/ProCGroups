/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.SigmaExactSequence
public import Nyll.ProCGroups.FiniteStepSolvableQuotients.SigmaResidualKernel

/-!
# Comparing the two orders of abelianization and pro-Sigma quotient

The existing Hilbert 90 criterion uses the abelianization of the pro-Sigma quotient. The
comparison uses the pro-Sigma quotient of the abelianization. Their universal properties
identify the actual kernels, with all primes in Sigma retained.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.Abelian

open ProC AbFaithfulness

universe u

variable (sigma : Set ℕ)
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

/-- The actual two-stage quotient maps kill precisely the same elements. -/
theorem sigmaAbelianizationProjection_eq_one_iff (g : G) :
    sigmaAbelianizationProjection sigma G g = 1 ↔
      AbelianProSigmaQuotient.mk sigma G g = 1 := by
  let f := AbelianProSigmaQuotient.lift sigma
    (sigmaAbelianizationProjection sigma G)
    (residualAbelianization_hasOpenNormalBasisInClass G)
  let l := lift_proCResidualCoreQuotient
    (FiniteGroupClass.sigmaGroup_fullFormation sigma).hereditary
    (AbelianProSigmaQuotient.mk sigma G)
    (AbelianProSigmaQuotient.hasOpenNormalBasisInClass sigma G)
  let b := TopologicalAbelianization.lift l
  constructor
  · intro h
    have he := congrArg b h
    change b (TopologicalAbelianization.mk _ (QuotientGroup.mk' _ g)) = b 1 at he
    rw [TopologicalAbelianization.lift_apply_mk, lift_proCResidualCoreQuotient_mk,
      map_one] at he
    exact he
  · intro h
    have he := congrArg f h
    rw [AbelianProSigmaQuotient.lift_apply_mk, map_one] at he
    exact he

namespace MixedAbelianProSigma

/-- The mixed kernel is exactly the kernel used in the existing relative Hilbert 90 theorem. -/
theorem kernel_eq_sigmaResidualKernel :
    kernel sigma G = sigmaResidualKernel sigma
      ⟨Subgroup.closedCommutator G, Subgroup.isClosed_closedCommutator G⟩ := by
  let D := Subgroup.closedCommutator G
  let : CompactSpace D :=
    (Subgroup.isClosed_closedCommutator G).isClosedEmbedding_subtypeVal.compactSpace
  apply congrArg (fun N : Subgroup D => N.map D.subtype)
  ext d
  change TopologicalAbelianization.mk D d ∈
    proCResidualCore (FiniteGroupClass.sigmaGroup sigma) (TopologicalAbelianization D) ↔ _
  rw [← QuotientGroup.eq_one_iff]
  exact (sigmaAbelianizationProjection_eq_one_iff sigma D d).symm

end MixedAbelianProSigma
end ProCGroups.Abelian
