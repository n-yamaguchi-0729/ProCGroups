/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.LinearAlgebra.Basis.Defs
public import StacksFrontier.GroupTheory.TorsionCardinalityZMod

import Nyll.ProCGroups.Abelian.TorsionPresentation

/-! # Bases of prime-power torsion groups from torsion cardinalities -/

@[expose] public section

open Submodule ProCGroups.Abelian

theorem AddCommGroup.nonempty_basis_zmod_pow_of_card_torsionBy (ℓ : ℕ) [Fact ℓ.Prime]
    {M : Type*} [AddCommGroup M] (r m : ℕ)
    (hcard : ∀ j ≤ m, Nat.card (torsionBy ℤ M ((ℓ ^ j : ℕ) : ℤ)) = (ℓ ^ j) ^ r)
    {V : Type*} [AddCommGroup V] [Module (ZMod (ℓ ^ m)) V]
    (ι : V →+ M) (hι : Function.Injective ι)
    (hιr : ∀ x : M, x ∈ ι.range ↔ ((ℓ ^ m : ℕ) : ℤ) • x = 0) :
    Nonempty (Module.Basis (Fin r) (ZMod (ℓ ^ m)) V) := by
  have hp : ℓ.Prime := Fact.out
  obtain ⟨e⟩ := nonempty_torsionBy_addEquiv_pi_zmod (H := M) (r := r)
    (pow_ne_zero m hp.ne_zero) fun d hd ↦ by
      obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow hp).mp hd
      exact hcard j hj
  let P : TorsionPresentation M (ℓ ^ m) V := TorsionPresentation.mk ι hι hιr
  let E := P.addEquiv.trans e
  exact ⟨Module.Basis.ofEquivFun
    (LinearEquiv.ofBijective (E.toAddMonoidHom.toZModLinearMap _) E.bijective)⟩
