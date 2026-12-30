/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ProCGroups.Abelian.FinitePowerKernel
public import Nyll.ProCGroups.Abelian.TopologicalAbelianization
public import Nyll.ProCGroups.ProC.Quotients.ClosedNormal

/-! # Finite torsion in abelianizations from finite characters -/

public section

universe u

namespace ProCGroups.Abelian

/-- A finite character group of exponent dividing `n` bounds the
`n`-torsion in the abelianization, also for noncommutative profinite groups. -/
theorem finite_abelianization_pow_ker_of_finite_characters
    (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [CompactSpace G] [TotallyDisconnectedSpace G] (n : ℕ) [NeZero n]
    (F : Type*) [Field F] [HasEnoughRootsOfUnity F n]
    [TopologicalSpace (rootsOfUnity n F)] [DiscreteTopology (rootsOfUnity n F)]
    [Finite (G →ₜ* rootsOfUnity n F)] :
    Finite (powMonoidHom (α := TopologicalAbelianization G) n).ker := by
  have : TotallyDisconnectedSpace (TopologicalAbelianization G) :=
    ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
      (Subgroup.closedCommutator G) (Subgroup.isClosed_closedCommutator G)
  have : Finite (TopologicalAbelianization G →ₜ* rootsOfUnity n F) :=
    Finite.of_equiv _ (TopologicalAbelianization.homEquiv _ _).symm
  exact finite_pow_ker_of_finite_characters (TopologicalAbelianization G) n F

end ProCGroups.Abelian
