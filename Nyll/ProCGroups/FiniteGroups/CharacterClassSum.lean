/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGroups.CharacterRecognition
public import Mathlib.GroupTheory.Index

/-!
# Integral central characters of finite groups

The class sum is scalar by Schur's lemma. It is integral over the
integers as the image of an element of the integral group ring.
-/

@[expose] public section

namespace ProCGroups.FiniteGroups

open Representation Module Finset

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) (g : G)

omit [FiniteDimensional ℂ V] in
private theorem classSum_commute [Fintype (conjugatesOf g)] (x : G) :
    Commute (∑ a : conjugatesOf g, ρ a.val) (ρ x) := by
  let e : conjugatesOf g ≃ conjugatesOf g :=
    (MulAut.conj x).toEquiv.subtypeEquiv fun a ↦ by
      have h : IsConj a (MulAut.conj x a) := isConj_iff.mpr ⟨x, rfl⟩
      exact ⟨fun ha ↦ IsConj.trans ha h, fun ha ↦ IsConj.trans ha h.symm⟩
  change (∑ a : conjugatesOf g, ρ a.val) * ρ x = _
  rw [sum_mul, mul_sum]
  rw [← Equiv.sum_comp e (fun a ↦ ρ a.val * ρ x)]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [← map_mul, ← map_mul]
  exact congrArg ρ (inv_mul_cancel_right (x * a.val) x)

omit [FiniteDimensional ℂ V] in
private theorem classSum_integral [Finite G] [Fintype (conjugatesOf g)] :
    IsIntegral ℤ (∑ a : conjugatesOf g, ρ a.val) := by
  let x := ∑ a : conjugatesOf g, MonoidAlgebra.of ℤ G a.val
  have hx : IsIntegral ℤ x := Algebra.IsIntegral.isIntegral x
  have hm := hx.map (MonoidAlgebra.lift ℤ (End ℂ V) G ρ)
  simpa only [x, map_sum, MonoidAlgebra.lift_of] using hm

/-- The normalized character multiplied by the size of the conjugacy
class is integral over the integers. -/
theorem exists_central_character [Finite G] [IsIrreducible ρ] :
    ∃ z : ℂ, IsIntegral ℤ z ∧
      (Subgroup.centralizer {g}).index * ρ.character g = (finrank ℂ V : ℂ) * z := by
  let : Fintype (conjugatesOf g) := Fintype.ofFinite _
  let T : IntertwiningMap ρ ρ := ⟨∑ a : conjugatesOf g, ρ a.val, classSum_commute ρ g⟩
  obtain ⟨z, hz⟩ := IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed.2 T
  have he : algebraMap ℂ (End ℂ V) z = ∑ a : conjugatesOf g, ρ a.val :=
    congrArg IntertwiningMap.toLinearMap hz
  have : Nontrivial V := by
    by_contra! h
    exact bot_ne_top (α := Subrepresentation ρ)
      (Subrepresentation.toSubmodule_injective (Subsingleton.elim _ _))
  refine ⟨z, (isIntegral_algebraMap_iff (B := End ℂ V)).mp ?_, ?_⟩
  · rw [he]
    exact classSum_integral ρ g
  have hc (a : conjugatesOf g) : ρ.character a.val = ρ.character g := by
    obtain ⟨x, hx⟩ := isConj_iff.mp a.property
    rw [← hx, char_conj]
  rw [Subgroup.index_centralizer_eq_ncard, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
    ← card_univ, ← nsmul_eq_mul, ← sum_const, ← sum_congr rfl (fun a _ ↦ hc a)]
  change ∑ a : conjugatesOf g, LinearMap.trace ℂ V (ρ a.val) = _
  rw [← map_sum, ← he, Algebra.algebraMap_eq_smul_one, map_smul, LinearMap.trace_one,
    smul_eq_mul, mul_comm]

end ProCGroups.FiniteGroups
