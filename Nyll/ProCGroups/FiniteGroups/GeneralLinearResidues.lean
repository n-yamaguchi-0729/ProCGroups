/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGroups.GeneralLinearKernel
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import Mathlib.RingTheory.ZMod.LocalRing

/-!
# General linear groups over prime-power residue rings

Ribes–Zalesskii, Exercise 2.3.12(a–c). The modulus exponent is positive.
Both the kernel description and the count work in dimension zero as well.
-/

@[expose] public section

namespace ProCGroups.GeneralLinear

open Matrix

variable (n : Type*) [DecidableEq n] [Fintype n] (p : ℕ) [Fact p.Prime]
  {m : ℕ} (hm : m ≠ 0)

/-- The order of GL over the field of p elements. -/
theorem card_prime :
    Nat.card (GL n (ZMod p)) =
      ∏ i : Fin (Fintype.card n), (p ^ Fintype.card n - p ^ i.val) := by
  rw [Nat.card_congr (GeneralLinearGroup.reindex (ZMod p) (Fintype.equivFin n)).toEquiv]
  simpa only [ZMod.card] using card_GL_field (𝔽 := ZMod p) (Fintype.card n)

/-- Reduction from modulus pᵐ to modulus p on invertible matrices. -/
def reducePrime : GL n (ZMod (p ^ m)) →* GL n (ZMod p) :=
  GeneralLinearGroup.map (ZMod.castHom (dvd_pow_self p hm) (ZMod p))

/-- Reduction is surjective, giving the quotient in the short exact sequence. -/
theorem reducePrime_surjective : Function.Surjective (reducePrime n p hm) := by
  have := ZMod.isLocalHom_castHom_pow (n := p) hm
  exact map_surjective n _ (ZMod.castHom_surjective _)

private theorem castHom_eq_zero_iff (a : ZMod (p ^ m)) :
    ZMod.castHom (dvd_pow_self p hm) (ZMod p) a = 0 ↔ (p : ZMod (p ^ m)) ∣ a := by
  constructor
  · obtain ⟨b, rfl⟩ := ZMod.natCast_zmod_surjective a
    rw [map_natCast, ZMod.natCast_eq_zero_iff]
    exact fun h ↦ Nat.cast_dvd_cast h
  · rintro ⟨b, rfl⟩
    rw [map_mul, map_natCast, ZMod.natCast_self, zero_mul]

/-- The reduction kernel consists of the identity plus a matrix of multiples of p. -/
theorem mem_ker_reducePrime (A : GL n (ZMod (p ^ m))) :
    A ∈ (reducePrime n p hm).ker ↔
      ∀ i j, (p : ZMod (p ^ m)) ∣ A.val i j - (1 : Matrix n n (ZMod (p ^ m))) i j := by
  unfold reducePrime
  rw [mem_ker_iff]
  exact forall_congr' fun _ ↦ forall_congr' fun _ ↦ castHom_eq_zero_iff p hm _

/-- The first congruence subgroup is a p-group of the stated order. -/
theorem card_ker_reducePrime :
    Nat.card (reducePrime n p hm).ker = p ^ ((m - 1) * Fintype.card n ^ 2) := by
  let f := ZMod.castHom (dvd_pow_self p hm) (ZMod p)
  have : IsLocalHom f := ZMod.isLocalHom_castHom_pow hm
  have hs : Function.Surjective f.toAddMonoidHom :=
    ZMod.castHom_surjective (dvd_pow_self p hm)
  have hk : Nat.card f.toAddMonoidHom.ker = p ^ (m - 1) := by
    have he := AddSubgroup.card_ker_mul_card_of_surjective hs
    rw [show Nat.card (ZMod p) = p from Nat.card_eq_fintype_card.trans (ZMod.card _),
      show Nat.card (ZMod (p ^ m)) = p ^ m from
        Nat.card_eq_fintype_card.trans (ZMod.card _)] at he
    apply Nat.mul_right_cancel (Fact.out : p.Prime).pos
    rw [he, ← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hm)]
  exact (card_kernel n f).trans (by rw [hk, pow_mul])

include hm in
/-- Order of the general linear group modulo a prime power. -/
theorem card_prime_pow :
    Nat.card (GL n (ZMod (p ^ m))) = p ^ ((m - 1) * Fintype.card n ^ 2) *
      ∏ i : Fin (Fintype.card n), (p ^ Fintype.card n - p ^ i.val) := by
  rw [← Subgroup.card_ker_mul_card_of_surjective (reducePrime_surjective n p hm),
    card_ker_reducePrime, card_prime]

end ProCGroups.GeneralLinear
