/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ProCGroups.FiniteStepSolvableQuotients.ProjectionKernelSolvable
public import Nyll.ProCGroups.Abelian.ArithmeticThreeStepCovers
public import Nyll.ProCGroups.Abelian.ArithmeticFirstQuotient

/-! # Solvability of the geometric kernels of marked arithmetic quotients -/

public section

universe u v

open ProCGroups.FiniteStepSolvableQuotients

namespace ProCGroups.Abelian

variable {P : Type u} {Γ : Type v} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [Group Γ] [TopologicalSpace Γ] (π : P →ₜ* Γ)

/-- The kernel of the first geometric truncation is solvable of
derived length at most one. -/
theorem isSolvable_ker_arithmeticFirstProjection :
    Group.IsSolvable (arithmeticFirstProjection π).toMonoidHom.ker := by
  refine isSolvable_ker_lift π (arithmeticFirstKernel π.toMonoidHom.ker) ?_ 1 le_rfl

namespace MixedAbelianProSigma

/-- The kernel after geometric metabelianization is solvable. -/
theorem isSolvable_ker_arithmeticMetabelianProjection :
    Group.IsSolvable (arithmeticMetabelianProjection π).toMonoidHom.ker :=
  isSolvable_ker_lift π _ (arithmeticSecondDerived_le π.toMonoidHom.ker) 2 le_rfl

/-- The kernel after the third geometric derived truncation is solvable. -/
theorem isSolvable_ker_arithmeticThreeStepProjection :
    Group.IsSolvable (arithmeticThreeStepProjection π).toMonoidHom.ker :=
  isSolvable_ker_lift π _ (arithmeticThirdDerived_le π.toMonoidHom.ker) 3 le_rfl

/-- Every mixed abelian pro-Sigma truncation retains a solvable
geometric kernel for any choice of primes. -/
theorem isSolvable_ker_arithmeticProjection (sigma : Set ℕ)
    [CompactSpace π.toMonoidHom.ker] :
    Group.IsSolvable (arithmeticProjection sigma π).toMonoidHom.ker := by
  refine isSolvable_ker_lift π (arithmeticKernel sigma π.toMonoidHom.ker) ?_ 2 ?_
  exact Subgroup.map_mono (secondDerived_le_kernel sigma)

end MixedAbelianProSigma

namespace MixedAbelianProP

/-- Every mixed abelian pro-p truncation retains a solvable geometric
kernel. -/
theorem isSolvable_ker_arithmeticProjection (p : ℕ) [Fact p.Prime]
    [CompactSpace π.toMonoidHom.ker] :
    Group.IsSolvable (arithmeticProjection p π).toMonoidHom.ker := by
  refine isSolvable_ker_lift π _ (arithmeticKernel_le p π.toMonoidHom.ker) 2 ?_
  exact Subgroup.map_mono ((MixedAbelianProSigma.secondDerived_le_kernel {p}).trans
    (MixedAbelianProSigma.kernel_le_proP {p} p rfl))

end MixedAbelianProP

end ProCGroups.Abelian
