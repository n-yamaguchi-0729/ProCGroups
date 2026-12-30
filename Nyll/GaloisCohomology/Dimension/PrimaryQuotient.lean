/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.Dimension.PrimaryVanishing

/-!
# Lifting primary torsion through quotients

A quotient of a torsion abelian group without p-torsion has no p-torsion.
It suffices that elements killed by p lift. This is the form used with
a connecting homomorphism in continuous cohomology.
-/

@[expose] public section

namespace ContinuousCohomology

open AddCommGroup

variable {M N : Type*} [AddCommGroup M] [AddCommGroup N] {p : ℕ}

/-- Any finite order in a group with zero p-primary part is prime to p. -/
theorem not_dvd_addOrderOf_of_primaryComponent_eq_bot (hp : p.Prime)
    (h : primaryComponent M p = ⊥) (x : M) (hx : IsOfFinAddOrder x) :
    ¬ p ∣ addOrderOf x := by
  rintro ⟨k, hk⟩
  have hpos := addOrderOf_pos_iff.mpr hx
  have he : p • (k • x) = 0 := by
    rw [← mul_smul, ← hk, addOrderOf_nsmul_eq_zero]
  have hd := addOrderOf_dvd_of_nsmul_eq_zero (primaryComponent_eq_bot_iff.mp h _ he)
  rw [hk] at hpos
  have hk' := Nat.pos_of_mul_pos_left hpos
  have hlt : k < p * k := by simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hp.one_lt hk'
  exact hlt.not_ge (hk ▸ Nat.le_of_dvd hk' hd)

/-- It is enough for p-killed elements to lift to a torsion group
whose primary part vanishes. -/
theorem primaryComponent_eq_bot_of_lift (hp : p.Prime) (f : M →+ N)
    (ht : IsAddTorsion M) (h : primaryComponent M p = ⊥)
    (hlift : ∀ y : N, p • y = 0 → ∃ x, f x = y) : primaryComponent N p = ⊥ := by
  apply primaryComponent_eq_bot_iff.mpr
  intro y hy
  obtain ⟨x, rfl⟩ := hlift y hy
  by_contra hne
  have : Fact p.Prime := ⟨hp⟩
  have hd : addOrderOf (f x) ∣ addOrderOf x := addOrderOf_dvd_of_nsmul_eq_zero
    (by rw [← map_nsmul, addOrderOf_nsmul_eq_zero, map_zero])
  rw [addOrderOf_eq_prime hy hne] at hd
  exact not_dvd_addOrderOf_of_primaryComponent_eq_bot hp h x (ht x) hd

end ContinuousCohomology
