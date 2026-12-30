/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.ProC.GroupPredicates.ProfiniteLinearGroups
public import Nyll.ProCGroups.FiniteGroups.GeneralLinearReduction
public import Nyll.ProCGroups.Order.PadicResidues
public import Mathlib.RingTheory.LocalRing.RingHom.Basic

/-!
# Reduction of the p-adic general linear group

Ribes–Zalesskii, Exercise 2.1.9. The reductions modulo p^m are
continuous epimorphisms. Their kernels form a decreasing family with
trivial intersection. The case m = 0 has trivial target.
-/

@[expose] public section

namespace ProCGroups.GeneralLinear

open Matrix

variable (n : Type*) [DecidableEq n] [Fintype n] (p : ℕ) [Fact p.Prime]

/-- Entrywise reduction of a p-adic invertible matrix modulo p^m. -/
noncomputable def padicReduction (m : ℕ) :
    GL n ℤ_[p] →ₜ* GL n (ZMod (p ^ m)) where
  toMonoidHom := GeneralLinearGroup.map (PadicInt.toZModPow m)
  continuous_toFun := (PadicInt.continuous_toZModPow m).generalLinearGroup_map

/-- Reducing an entry is the same as taking that entry after reduction. -/
theorem padicReduction_apply (m : ℕ) (A : GL n ℤ_[p]) (i j : n) :
    (padicReduction n p m A).val i j = PadicInt.toZModPow m (A.val i j) :=
  rfl

/-- Every invertible matrix over the finite residue ring lifts to a
p-adic invertible matrix. -/
theorem padicReduction_surjective (m : ℕ) :
    Function.Surjective (padicReduction n p m) := by
  by_cases hm : m = 0
  · subst m
    have : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
    exact fun _ ↦ ⟨1, Units.ext (Subsingleton.elim _ _)⟩
  have : Nontrivial (ZMod (p ^ m)) := ZMod.nontrivial_iff.mpr
    (Nat.one_lt_pow hm (Fact.out : p.Prime).one_lt).ne'
  have hs : Function.Surjective (PadicInt.toZModPow m : ℤ_[p] →+* ZMod (p ^ m)) := by
    intro a
    obtain ⟨z, rfl⟩ := ZMod.intCast_surjective a
    exact ⟨(z : ℤ_[p]), map_intCast _ _⟩
  have := IsLocalHom.of_surjective _ hs
  exact map_surjective n _ hs

/-- Transition from any higher precision agrees with direct reduction. -/
theorem map_padicReduction {a b : ℕ} (h : a ≤ b) (A : GL n ℤ_[p]) :
    GeneralLinearGroup.map (ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ a)))
      (padicReduction n p b A) = padicReduction n p a A := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  exact DFunLike.congr_fun (PadicInt.zmod_cast_comp_toZModPow a b h) (A.val i j)

/-- The kernel consists of matrices congruent to the identity modulo p^m. -/
theorem mem_ker_padicReduction_iff (m : ℕ) (A : GL n ℤ_[p]) :
    A ∈ (padicReduction n p m).toMonoidHom.ker ↔
      ∀ i j, (p : ℤ_[p]) ^ m ∣ A.val i j - (1 : Matrix n n ℤ_[p]) i j := by
  refine (mem_ker_iff (PadicInt.toZModPow m) A).trans ?_
  simp only [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]

/-- The congruence subgroups decrease with the exponent. -/
theorem ker_padicReduction_antitone :
    Antitone (fun m ↦ (padicReduction n p m).toMonoidHom.ker) := by
  intro a b h A hA
  rw [MonoidHom.mem_ker] at hA ⊢
  exact (map_padicReduction n p h A).symm.trans <|
    (congrArg (GeneralLinearGroup.map _) hA).trans (map_one _)

/-- An invertible matrix is determined by all its finite reductions. -/
theorem eq_one_of_forall_padicReduction {A : GL n ℤ_[p]}
    (h : ∀ m, padicReduction n p m A = 1) : A = 1 := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  apply PadicInt.ext_of_toZModPow.mp
  intro m
  have he := (h m).trans (map_one (padicReduction n p m)).symm
  exact congrArg (fun B : GL n (ZMod (p ^ m)) ↦ B.val i j) he

end ProCGroups.GeneralLinear
