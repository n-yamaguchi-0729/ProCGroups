/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.PadicAbelianization

/-!
# Actual finite characters of a finite p-adic product

Evaluation at the standard basis identifies the continuous cyclic characters with their
arbitrary finite tuple of values.
-/

@[expose] public section

noncomputable section

universe u

namespace ProCGroups.FreeProC

open ProCGroups.Completion

variable (p : ℕ) [Fact p.Prime] {I : Type u} [Fintype I]

omit [Fact p.Prime] in
/-- The cyclic p-power coefficient group has its defining exponent. -/
theorem zmodPower_pow (n : ℕ) (a : Multiplicative (ZMod (p ^ n))) :
    a ^ p ^ n = 1 := by
  apply Multiplicative.toAdd.injective
  change (p ^ n) • a.toAdd = 0
  rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

/-- Every tuple of cyclic p-power values extends to a continuous character of the product. -/
def padicProductCharacter (n : ℕ) (v : I → Multiplicative (ZMod (p ^ n))) :
    (I → ULift.{u} (Multiplicative ℤ_[p])) →ₜ* Multiplicative (ZMod (p ^ n)) where
  toFun a := ∏ i, finitePadicPower p (v i) n (zmodPower_pow p n (v i)) (a i).down
  map_one' := by
    simp only [Pi.one_apply, ULift.one_down, map_one, Finset.prod_const_one]
  map_mul' a b := by
    simp only [Pi.mul_apply, ULift.mul_down, map_mul, Finset.prod_mul_distrib]
  continuous_toFun := continuous_finsetProd _ fun i _ =>
    (finitePadicPower p (v i) n (zmodPower_pow p n (v i))).continuous.comp
      (continuous_uliftDown.comp (continuous_apply i))

/-- Evaluation recovers each prescribed basis value. -/
theorem padicProductCharacter_basis (n : ℕ)
    (v : I → Multiplicative (ZMod (p ^ n))) (i : I) :
    padicProductCharacter p n v (padicBasisVector p i) = v i := by
  classical
  change (∏ j, finitePadicPower p (v j) n _
    ((Pi.mulSingle i (ULift.up (Multiplicative.ofAdd 1)) :
      I → ULift.{u} (Multiplicative ℤ_[p])) j).down) = v i
  rw [Finset.prod_eq_single i]
  · rw [Pi.mulSingle_eq_same]
    simpa only [Int.cast_one, zpow_one] using
      finitePadicPower_int p (v i) n (zmodPower_pow p n (v i)) 1
  · intro j _ hji
    rw [Pi.mulSingle_eq_of_ne hji, ULift.one_down, map_one]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

/-- Continuous finite characters of the actual product are exactly finite tuples of values. -/
def padicProductCharacterEquiv (n : ℕ) :
    ((I → ULift.{u} (Multiplicative ℤ_[p])) →ₜ* Multiplicative (ZMod (p ^ n))) ≃
      (I → Multiplicative (ZMod (p ^ n))) where
  toFun χ i := χ (padicBasisVector p i)
  invFun := padicProductCharacter p n
  left_inv χ := by
    let up : Multiplicative (ZMod (p ^ n)) →ₜ* ULift.{u} (Multiplicative (ZMod (p ^ n))) :=
      { toFun := ULift.up
        map_one' := rfl
        map_mul' _ _ := rfl
        continuous_toFun := continuous_uliftUp }
    have h := padicCoordinates_hom_ext p
      (up.comp (padicProductCharacter p n (fun i => χ (padicBasisVector p i))))
      (up.comp χ) (fun i => congrArg ULift.up (padicProductCharacter_basis p n _ i))
    ext a
    exact congrArg ULift.down (DFunLike.congr_fun h a)
  right_inv v := funext (padicProductCharacter_basis p n v)

/-- The actual continuous p^n-character count of a d-dimensional p-adic product is p^(nd). -/
theorem natCard_padicProductCharacters (n : ℕ) :
    Nat.card ((I → ULift.{u} (Multiplicative ℤ_[p])) →ₜ* Multiplicative (ZMod (p ^ n))) =
      (p ^ n) ^ Fintype.card I := by
  classical
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  rw [Nat.card_congr (padicProductCharacterEquiv p n), Nat.card_eq_fintype_card,
    Fintype.card_fun, Fintype.card_multiplicative, ZMod.card]

end ProCGroups.FreeProC
