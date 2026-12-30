module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/


public import Nyll.ProCGroups.Abelian.SigmaResidualComparison
public import Nyll.GaloisCohomology.FormalHilbert90.SigmaQuotientSlimness
public import Nyll.GaloisCohomology.FormalHilbert90.TrivialOrientationCriterion
public import Nyll.ProCGroups.Abelian.PrimaryQuotientSplitting

/-!
# The existing torsion and Hilbert 90 arguments for the actual mixed Sigma quotient
-/

public section


noncomputable section

open ProCGroups.ProC ProCGroups.FiniteStepSolvableQuotients
open AbFaithfulness

namespace ProCGroups.Abelian

universe u

/-- The actual primary quotient of a torsion-free profinite abelian group is torsion-free.
The existing primary product equivalence supplies its embedding into the original group. -/
theorem isMulTorsionFree_primaryQuotient
    (p : ℕ) [Fact p.Prime]
    (A : Type u) [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]
    [CompactSpace A] [T2Space A] [TotallyDisconnectedSpace A] [IsMulTorsionFree A] :
    IsMulTorsionFree (A ⧸ proCResidualCore (FiniteGroupClass.pGroup p) A) := by
  let e := primaryQuotientPairEquiv p A
  let f := e.symm.toMulEquiv.toMonoidHom.comp (MonoidHom.inl _ _)
  apply Function.Injective.isMulTorsionFree f
  intro x y h
  exact congrArg Prod.fst (e.symm.injective h)

namespace MixedAbelianProSigma

variable (sigma : Set ℕ) (G : ProfiniteGrp.{u})

/-- Ab-torsion-freeness supplies torsion-freeness of the actual mixed quotient for every Sigma. -/
theorem isTorsionFreeGroup_quotient_of_isAbTorsionFree
    (hG : IsAbTorsionFree G) : IsTorsionFreeGroup (Quotient (G := G) sigma) := by
  let D : ClosedSubgroup G :=
    ⟨Subgroup.closedCommutator G, Subgroup.isClosed_closedCommutator G⟩
  let : CompactSpace (D : Subgroup G) := D.isClosed'.isClosedEmbedding_subtypeVal.compactSpace
  let : IsMulTorsionFree (TopologicalAbelianization G) :=
    isMulTorsionFree_topologicalAbelianization_of_isAbTorsionFree hG
  let : IsMulTorsionFree (TopologicalAbelianization (D : Subgroup G)) :=
    isMulTorsionFree_topologicalAbelianization_of_closedSubgroup hG D
  let : TotallyDisconnectedSpace (TopologicalAbelianization (D : Subgroup G)) :=
    ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
      (Subgroup.closedCommutator (D : Subgroup G)) (Subgroup.isClosed_closedCommutator _)
  intro q hq
  obtain ⟨n, hn, hqn⟩ := hq.exists_pow_eq_one
  have ha : toAbelianization sigma q = 1 := by
    apply (pow_eq_one_iff_left (Nat.ne_of_gt hn)).mp
    rw [← map_pow, hqn, map_one]
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (kernel sigma G) q
  have hg : g ∈ Subgroup.closedCommutator G :=
    TopologicalAbelianization.mk_eq_one_iff.mp ha
  let d : (D : Subgroup G) := ⟨g, hg⟩
  apply (QuotientGroup.eq_one_iff (N := kernel sigma G) g).mpr
  rw [kernel_eq_sigmaResidualKernel]
  apply mem_sigmaResidualKernel_of_primaryProjections sigma D d
  intro p _ hp
  let A := TopologicalAbelianization (D : Subgroup G)
  let : IsMulTorsionFree (A ⧸ proCResidualCore (FiniteGroupClass.pGroup p) A) :=
    isMulTorsionFree_primaryQuotient p A
  have hmem : (d ^ n : (D : Subgroup G)).val ∈ sigmaResidualKernel sigma D := by
    rw [← kernel_eq_sigmaResidualKernel]
    exact (QuotientGroup.eq_one_iff (N := kernel sigma G) (g ^ n)).mp
      ((map_pow (QuotientGroup.mk' (kernel sigma G)) g n).trans hqn)
  have hprimary := primaryProjection_eq_one_of_mem_sigmaResidualKernel sigma D
    (d ^ n) hmem p hp
  rw [map_pow, map_pow] at hprimary
  exact (pow_eq_one_iff_left (Nat.ne_of_gt hn)).mp hprimary

/-- The existing relative Hilbert 90 theorem applies to the exact mixed Sigma quotient.
The original group's Sigma-ab-faithfulness is required explicitly at this group-theoretic stage. -/
theorem center_eq_bot_quotient_of_isAbTorsionFree_of_isSigmaAbFaithful
    (hG : IsAbTorsionFree G) (hfaith : IsSigmaAbFaithful sigma G) :
    Subgroup.center (Quotient (G := G) sigma) = ⊥ := by
  let D : ClosedSubgroup G :=
    ⟨Subgroup.closedCommutator G, Subgroup.isClosed_closedCommutator G⟩
  have hd : (D : Subgroup G) ≤ topDerivedTop G 1 := by
    intro g hg
    rw [← topologicalAbelianization_profiniteKernelSubgroup_eq_topDerivedTop_one]
    exact TopologicalAbelianization.mk_eq_one_iff.mpr hg
  have hc : Subgroup.center (G ⧸ sigmaResidualKernel sigma D) = ⊥ :=
    (sigmaQuotient_centerfree_and_slim_of_formalHilbert90 sigma G hfaith D hd
      (fun p _ _ _ => ⟨1, formalHilbert90_trivial_of_isAbTorsionFree G hG⟩)).1
  let e := QuotientGroup.quotientMulEquivOfEq (kernel_eq_sigmaResidualKernel sigma G)
  apply le_antisymm ?_ bot_le
  intro z hz
  change z = 1
  apply e.injective
  rw [map_one]
  have he : e z ∈ Subgroup.center (G ⧸ sigmaResidualKernel sigma D) := by
    rw [← Subgroup.map_center_eq e]
    exact ⟨z, hz, rfl⟩
  exact Subgroup.mem_bot.mp (hc ▸ he)

end MixedAbelianProSigma
end ProCGroups.Abelian
