module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.ProCGroups.Abelian.SigmaCenterCriterion
public import Nyll.ProCGroups.GroupTheory.PrimeTorsionCriterion
public import Nyll.ProCGroups.Topologies.OpenSubgroup

/-! # Torsion-freeness of the abelian pro-Σ quotient -/

public section

noncomputable section

namespace ProCGroups.Abelian

open ProC AbFaithfulness

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

private theorem isMulTorsionFree_abelianProSigmaQuotient_closedSubgroup
    (sigma : Set ℕ) (D : ClosedSubgroup G)
    (hD : IsMulTorsionFree (TopologicalAbelianization (D : Subgroup G))) :
    IsMulTorsionFree (AbelianProSigmaQuotient sigma (D : Subgroup G)) := by
  let : CompactSpace (D : Subgroup G) :=
    D.isClosed'.isClosedEmbedding_subtypeVal.compactSpace
  let A := TopologicalAbelianization (D : Subgroup G)
  let : TotallyDisconnectedSpace A := ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
    (Subgroup.closedCommutator (D : Subgroup G)) (Subgroup.isClosed_closedCommutator _)
  let : IsMulTorsionFree A := hD
  have hker (d : (D : Subgroup G)) :
      (d : G) ∈ sigmaResidualKernel sigma D ↔
        AbelianProSigmaQuotient.mk sigma (D : Subgroup G) d = 1 :=
    (mem_sigmaResidualKernel_iff sigma D d).trans
      (sigmaAbelianizationProjection_eq_one_iff sigma (D : Subgroup G) d)
  apply isMulTorsionFree_of_prime_torsion_trivial
  intro n hn a ha
  obtain ⟨d, rfl⟩ := AbelianProSigmaQuotient.surjective_mk sigma (D : Subgroup G) a
  apply (hker d).mp
  apply mem_sigmaResidualKernel_of_primaryProjections sigma D d
  intro p hp hmem
  let : IsMulTorsionFree (A ⧸ proCResidualCore (FiniteGroupClass.pGroup p) A) :=
    isMulTorsionFree_primaryQuotient p A
  have hpow : ((d ^ n : (D : Subgroup G)) : G) ∈ sigmaResidualKernel sigma D :=
    (hker (d ^ n)).mpr ((map_pow _ _ _).trans ha)
  have h := primaryProjection_eq_one_of_mem_sigmaResidualKernel sigma D (d ^ n) hpow p hmem
  rw [map_pow, map_pow] at h
  exact (pow_eq_one_iff_left hn.ne_zero).mp h

/-- If the full topological abelianization is torsion-free, then so is its
maximal pro-Σ quotient, for an arbitrary set of primes. -/
theorem isMulTorsionFree_abelianProSigmaQuotient (sigma : Set ℕ)
    (hG : IsMulTorsionFree (TopologicalAbelianization G)) :
    IsMulTorsionFree (AbelianProSigmaQuotient sigma G) := by
  let D : ClosedSubgroup G := ⟨⊤, isClosed_univ⟩
  let e : (D : Subgroup G) ≃ₜ* G := OpenSubgroup.topContinuousMulEquiv G
  let : CompactSpace (D : Subgroup G) :=
    D.isClosed'.isClosedEmbedding_subtypeVal.compactSpace
  let : IsMulTorsionFree (TopologicalAbelianization G) := hG
  have hD : IsMulTorsionFree (TopologicalAbelianization (D : Subgroup G)) :=
    (TopologicalAbelianization.congr e).symm.isMulTorsionFree
  let : IsMulTorsionFree (AbelianProSigmaQuotient sigma (D : Subgroup G)) :=
    isMulTorsionFree_abelianProSigmaQuotient_closedSubgroup sigma D hD
  let f := AbelianProSigmaQuotient.map sigma (ContinuousMonoidHom.ofClass e.symm)
  let g := AbelianProSigmaQuotient.map sigma (ContinuousMonoidHom.ofClass e)
  have hfg : Function.LeftInverse g f := by
    intro a
    obtain ⟨x, rfl⟩ := AbelianProSigmaQuotient.surjective_mk sigma G a
    simp only [f, g, AbelianProSigmaQuotient.map_apply_mk]
    change AbelianProSigmaQuotient.mk sigma G (e (e.symm x)) =
      AbelianProSigmaQuotient.mk sigma G x
    rw [e.apply_symm_apply]
  exact Function.Injective.isMulTorsionFree f.toMonoidHom hfg.injective

end ProCGroups.Abelian
