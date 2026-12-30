/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Completion.CanonicalHom
public import Nyll.ProCGroups.Completion.InfiniteCyclic
public import Nyll.ProCGroups.Completion.ProfinitePowers

/-!
# The completion of the infinite cyclic group

For every class containing the finite cyclic groups, the ring of
profinite integers, considered additively, is a completion of the
infinite cyclic group.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.Completion

open FiniteGroupClass ProC

/-- The continuous homomorphism from the discrete infinite cyclic group
given by integer casts, using multiplicative notation for addition. -/
def integerMap (R : Type*) [Ring R] [TopologicalSpace R] :
    Multiplicative ℤ →ₜ* Multiplicative R :=
  ⟨(Int.castRingHom R).toAddMonoidHom.toMultiplicative, continuous_of_discreteTopology⟩

/-- The positive generator goes to the unit of the coefficient ring. -/
theorem integerMap_one (R : Type*) [Ring R] [TopologicalSpace R] :
    integerMap R (Multiplicative.ofAdd 1) = Multiplicative.ofAdd 1 :=
  congrArg Multiplicative.ofAdd Int.cast_one

/-- The universal property of the profinite integers for any class
containing all finite cyclic groups. -/
theorem isProCCompletion_profiniteInteger_of_cyclic {C : FiniteGroupClass.{0}}
    (hc : ∀ {Q : Type} [Group Q], cyclic Q → C Q) :
    IsProCCompletion C (Multiplicative ℤ) (Multiplicative ProfiniteInteger)
      (integerMap ProfiniteInteger) := by
  have hF : HasOpenNormalBasisInClass cyclic (Multiplicative ProfiniteInteger) :=
    hasCyclicOpenNormalBasis_multiplicative_proCInteger_allFinite
  apply isProCCompletion_of_generator (hF.mono hc)
    denseRange_multiplicativeIntToProCInteger_allFinite
  intro G _ _ _ _ _ _ _ g
  refine ⟨profinitePowerHom g, ?_⟩
  rw [integerMap_one, profinitePowerHom_one]

/-- **Ribes–Zalesskii, Example 2.1.6(2).** The ordinary profinite
integers realize the profinite completion of the infinite cyclic group. -/
theorem isProCCompletion_profiniteInteger :
    IsProCCompletion allFinite (Multiplicative ℤ) (Multiplicative ProfiniteInteger)
      (integerMap ProfiniteInteger) :=
  isProCCompletion_profiniteInteger_of_cyclic fun h ↦ h.1

/-- Canonical comparison of the abstract pro-finite completion with
the ring model of the profinite integers. -/
def completionEquivProfiniteInteger :
    proCCompletion allFinite allFinite_formation (Multiplicative ℤ) ≃ₜ*
      Multiplicative ProfiniteInteger :=
  (proCCompletion_isProCCompletion allFinite allFinite_formation allFinite_hereditary
    (Multiplicative ℤ)).continuousMulEquiv isProCCompletion_profiniteInteger

/-- On the original integers, the comparison is the ordinary cast. -/
@[simp]
theorem completionEquivProfiniteInteger_apply (n : ℤ) :
    completionEquivProfiniteInteger
      (canonicalHom allFinite_formation (Multiplicative ℤ) (Multiplicative.ofAdd n)) =
        Multiplicative.ofAdd (n : ProfiniteInteger) :=
  IsProCCompletion.continuousMulEquiv_apply_completionMap _ _ _

end ProCGroups.Completion
