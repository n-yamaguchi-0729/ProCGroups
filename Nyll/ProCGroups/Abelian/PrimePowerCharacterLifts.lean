/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.PrimePowerCharacters
public import Nyll.ProCGroups.Abelian.CharacterFixedQuotients

/-! # Detection of prime torsion by liftable characters -/

@[expose] public section

noncomputable section

namespace ProCGroups.Abelian

/-- Reduction kills every element annihilated by p at the next cyclic level. -/
theorem cyclicReduction_eq_zero_of_prime_nsmul {p n : ℕ} [Fact p.Prime]
    (z : ZMod (p ^ (n + 1))) (hz : p • z = 0) :
    ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n)) z = 0 := by
  have : NeZero (p ^ (n + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have hdiv : p ^ (n + 1) ∣ p * z.val := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    simpa only [Nat.cast_mul, ZMod.natCast_zmod_val, nsmul_eq_mul] using hz
  have hdiv' : p ^ n ∣ z.val := by
    apply (Nat.mul_dvd_mul_iff_left (Fact.out : p.Prime).pos).mp
    exact (dvd_of_eq (pow_succ' p n).symm).trans hdiv
  rw [← ZMod.natCast_zmod_val z, map_natCast]
  exact (ZMod.natCast_eq_zero_iff _ _).mpr hdiv'

/-- An abelian pro-p group whose finite characters lift has no p-torsion. -/
theorem eq_one_of_prime_pow_of_character_lifts
    {p : ℕ} [Fact p.Prime]
    {A : Type*} [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A] [T2Space A]
    (hA : ProC.HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) A)
    (hlift : ∀ (n : ℕ) (χ : A →ₜ* Multiplicative (ZMod (p ^ n))),
      ∃ ψ : A →ₜ* Multiplicative (ZMod (p ^ (n + 1))),
        ∀ a, ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n))
          (ψ a).toAdd = (χ a).toAdd)
    (a : A) (ha : a ^ p = 1) : a = 1 := by
  by_contra hne
  obtain ⟨n, _hn, χ, hχ⟩ := exists_primePower_character_proP hA hne
  obtain ⟨ψ, hψ⟩ := hlift n χ
  have hp : p • (ψ a).toAdd = 0 := by
    have hm : ψ a ^ p = 1 := by rw [← map_pow, ha, map_one]
    exact congrArg Multiplicative.toAdd hm
  apply hχ
  change (χ a).toAdd = 0
  rw [← hψ a]
  exact cyclicReduction_eq_zero_of_prime_nsmul (ψ a).toAdd hp

end ProCGroups.Abelian
