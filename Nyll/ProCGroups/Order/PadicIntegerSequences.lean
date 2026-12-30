/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Order.SequenceQuotient
public import Nyll.GaloisCohomology.ProfiniteIntegers.PadicInverseLimit

/-!
# The p-adic integers as classes of natural sequences

Ribes–Zalesskii, Exercise 2.1.8(2). A residue at level n is taken
modulo p^n. Level zero is harmless because its quotient is trivial.
-/

@[expose] public section

namespace ProCGroups.ResidueSequences

variable (p : ℕ) [Fact p.Prime]

/-- The usual compatibility condition for a sequence of p-adic residues. -/
theorem mem_compatible_powers_iff (a : ℕ → ℕ) :
    a ∈ compatible (fun n ↦ p ^ n) ↔ ∀ m n, m ≤ n → a n ≡ a m [MOD p ^ m] := by
  have hp := (Fact.out : p.Prime).one_lt
  exact ⟨fun h m n hm ↦ h m n (pow_dvd_pow _ hm),
    fun h m n hd ↦ h m n ((Nat.pow_dvd_pow_iff_le_right hp).mp hd)⟩

omit [Fact p.Prime] in
/-- Reducing a compatible sequence to a lower precision commutes
with the transition between the finite residue rings. -/
theorem project_powers_transition (m n : ℕ) (h : m ≤ n) :
    (ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m))).comp
      (project (fun k ↦ p ^ k) n) = project (fun k ↦ p ^ k) m := by
  apply RingHom.ext
  exact project_transition (fun k ↦ p ^ k) (i := m) (j := n) (pow_dvd_pow p h)

/-- The p-adic integer specified by a sequence of natural representatives. -/
noncomputable def padicValue : compatible (fun n ↦ p ^ n) →+* ℤ_[p] :=
  PadicInt.lift (project_powers_transition p)

/-- Reduction of the p-adic integer recovers the prescribed residue. -/
theorem reduce_padicValue (a : compatible (fun n ↦ p ^ n)) (i : ℕ) :
    PadicInt.toZModPow i (padicValue p a) = project (fun n ↦ p ^ n) i a :=
  DFunLike.congr_fun (PadicInt.lift_spec (project_powers_transition p) i) a

/-- The reductions are compatible for all divisibilities of moduli. -/
theorem padic_transition (m n : ℕ) (h : p ^ m ∣ p ^ n) (x : ℤ_[p]) :
    ZMod.castHom h (ZMod (p ^ m)) (PadicInt.toZModPow n x) = PadicInt.toZModPow m x :=
  PadicInt.cast_toZModPow m n
    ((Nat.pow_dvd_pow_iff_le_right (Fact.out : p.Prime).one_lt).mp h) x

/-- Pointwise arithmetic on compatible classes gives the p-adic integer ring. -/
noncomputable def padicEquiv :
    (congruence (fun n ↦ p ^ n)).Quotient ≃+* ℤ_[p] :=
  quotientEquiv PadicInt.toZModPow (padic_transition p)
    (fun _ _ ↦ PadicInt.ext_of_toZModPow.mp) (padicValue p) (reduce_padicValue p)

/-- The nth entry specifies the reduction modulo p^n. -/
theorem reduce_padicEquiv (a : compatible (fun n ↦ p ^ n)) (i : ℕ) :
    PadicInt.toZModPow i (padicEquiv p (classOf _ a)) = (a.val i : ZMod (p ^ i)) :=
  reduce_padicValue p a i

/-- Reduction of a constant integer sequence gives its usual p-adic image. -/
theorem padicEquiv_ofInt (z : ℤ) :
    padicEquiv p (classOf _ (ofInt (fun n ↦ p ^ n) z)) = (z : ℤ_[p]) :=
  quotientEquiv_ofInt PadicInt.toZModPow (padic_transition p)
    (fun _ _ ↦ PadicInt.ext_of_toZModPow.mp) (padicValue p) (reduce_padicValue p) z

end ProCGroups.ResidueSequences
