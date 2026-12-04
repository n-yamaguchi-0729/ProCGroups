/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteStepSolvableQuotients.Faithfulness.SigmaAllPrimes
public import Nyll.ProCGroups.FiniteStepSolvableQuotients.Faithfulness.SigmaMaximalQuotient
public import Nyll.ProCGroups.ProC.Quotients.ClosedNormal
public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Basic

/-!
# Ab-faithfulness under changes of the prime set

Ab-faithfulness is monotone in the prime set and passes to the maximal pro-Σ quotient.
-/

@[expose] public section

noncomputable section

namespace AbFaithfulness

open ProCGroups ProCGroups.ProC
open ProCGroups.FiniteStepSolvableQuotients

universe u

/-- Allowing all primes recovers ordinary ab-faithfulness. Enlarging `Σ`
preserves `Σ`-ab-faithfulness, and the maximal pro-`Σ` quotient inherits it.
For a singleton set of primes, both the original group and its maximal
pro-`ℓ` quotient are ordinarily ab-faithful. -/
theorem sigmaAbFaithful_primeSet_properties
    {sigma : Set ℕ} (G : ProfiniteGrp.{u}) :
    (IsSigmaAbFaithful Set.univ G ↔ IsAbFaithful G) ∧
      (IsSigmaAbFaithful sigma G →
        let Q := G ⧸ proCResidualCore (FiniteGroupClass.sigmaGroup sigma) G
        letI : TotallyDisconnectedSpace Q :=
          totallyDisconnectedSpace_quotient_closedNormal
            (proCResidualCore (FiniteGroupClass.sigmaGroup sigma) G)
            (proCResidualCore_isClosed (FiniteGroupClass.sigmaGroup sigma) G)
        (∀ tau : Set ℕ, sigma ⊆ tau → IsSigmaAbFaithful tau G) ∧
          IsSigmaAbFaithful sigma Q ∧
          (∀ ell : ℕ, sigma = {ell} →
            IsAbFaithful G ∧ IsAbFaithful Q)) := by
  refine ⟨isSigmaAbFaithful_univ_iff (G := G), ?_⟩
  intro hG
  let Q := G ⧸ proCResidualCore (FiniteGroupClass.sigmaGroup sigma) G
  let : TotallyDisconnectedSpace Q :=
    totallyDisconnectedSpace_quotient_closedNormal
      (proCResidualCore (FiniteGroupClass.sigmaGroup sigma) G)
      (proCResidualCore_isClosed (FiniteGroupClass.sigmaGroup sigma) G)
  change (∀ tau : Set ℕ, sigma ⊆ tau → IsSigmaAbFaithful tau G) ∧
    IsSigmaAbFaithful sigma Q ∧
    (∀ ell : ℕ, sigma = {ell} → IsAbFaithful G ∧ IsAbFaithful Q)
  have hQ : IsAbFaithful Q := hG.isAbFaithful_residualQuotient
  refine ⟨?_, ?_, ?_⟩
  · intro tau hsub
    exact IsSigmaAbFaithful.mono hsub hG
  · exact (isSigmaAbFaithful_iff_isAbFaithful_of_proSigma
      (G := Q) (sigma := sigma)
      (proCResidualCoreQuotient_hasOpenNormalBasisInClass
        (G := G) (FiniteGroupClass.sigmaGroup_formation sigma))).2 hQ
  · intro ell _
    exact ⟨hG.isAbFaithful, hQ⟩

end AbFaithfulness
