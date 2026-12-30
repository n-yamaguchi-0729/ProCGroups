/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Completion.IntegerCompletion
public import Nyll.ProCGroups.Completion.PadicCoefficients
public import Nyll.ProCGroups.Completion.PadicPowers
public import Nyll.ProCGroups.FiniteGroups.PGroupFormation
public import Nyll.ProCGroups.Order.PadicResidues

/-!
# The pro-p completion of the infinite cyclic group
-/

@[expose] public section

noncomputable section

namespace ProCGroups.Completion

open FiniteGroupClass ProC

variable (p : ℕ) [Fact p.Prime]

/-- The additive group of p-adic integers is pro-p, via its presentation
by the cyclic residue groups of p-power order. -/
theorem hasOpenNormalBasisInClass_padicInt :
    HasOpenNormalBasisInClass (pGroup p) (Multiplicative ℤ_[p]) := by
  let hC := pGroup_formation.{0} p
  have : Nonempty (ProCIntegerIndex (pGroup.{0} p)) :=
    ⟨ProCIntegerIndex.terminal hC.containsTrivialQuotients⟩
  have h := hasOpenNormalBasisInClass_multiplicative_proCInteger hC.isomClosed
    hC.quotientClosed (ProCIntegerIndex.directed_of_formation hC)
  exact h.ofContinuousMulEquiv
    ⟨(proPIntegerPadicEquiv p).toAddEquiv.toMultiplicative,
      continuous_proPIntegerToPadic p, continuous_proPIntegerPadicEquiv_symm p⟩

/-- **Ribes–Zalesskii, Example 2.1.6(2).** The pro-p completion of
the infinite cyclic group is the additive group of p-adic integers. -/
theorem isProCCompletion_padicInt :
    IsProCCompletion (pGroup p) (Multiplicative ℤ) (Multiplicative ℤ_[p])
      (integerMap ℤ_[p]) := by
  have hd : DenseRange (integerMap ℤ_[p]) := PadicInt.denseRange_intCast
  apply isProCCompletion_of_generator (hasOpenNormalBasisInClass_padicInt p) hd
  intro G _ _ _ _ _ _ hG g
  refine ⟨padicPowerHom p hG g, ?_⟩
  rw [integerMap_one, padicPowerHom_one]

/-- Canonical comparison with the p-adic integer ring. -/
def completionEquivPadicInt :
    proCCompletion (pGroup p) (pGroup_formation p) (Multiplicative ℤ) ≃ₜ*
      Multiplicative ℤ_[p] :=
  (proCCompletion_isProCCompletion (pGroup p) (pGroup_formation p)
    (pGroup_fullFormation p).hereditary (Multiplicative ℤ)).continuousMulEquiv
      (isProCCompletion_padicInt p)

/-- The comparison sends each integer to its p-adic cast. -/
@[simp]
theorem completionEquivPadicInt_apply (n : ℤ) :
    completionEquivPadicInt p
      (canonicalHom (pGroup_formation p) (Multiplicative ℤ) (Multiplicative.ofAdd n)) =
        Multiplicative.ofAdd (n : ℤ_[p]) :=
  IsProCCompletion.continuousMulEquiv_apply_completionMap _ _ _

end ProCGroups.Completion
