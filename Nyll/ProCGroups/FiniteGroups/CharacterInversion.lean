/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGroups.CharacterDecomposition

/-!
# Inversion of complex characters and the regular character

Restriction to a cyclic subgroup reduces complex conjugation to
the one-dimensional case, where the character takes root-of-unity values.
-/

@[expose] public section

namespace ProCGroups.FiniteGroups

open Representation Module
open scoped ComplexConjugate

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- In dimension one the character itself is multiplicative. -/
theorem character_mul_of_finrank_one (ρ : Representation ℂ G V)
    (hd : finrank ℂ V = 1) (g h : G) :
    ρ.character (g * h) = ρ.character g * ρ.character h := by
  obtain ⟨c, hc, -⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one hd (ρ g)
  unfold character
  rw [map_mul, hc, smul_mul_assoc, map_smul, map_smul, LinearMap.trace_id, hd,
    Nat.cast_one, smul_eq_mul, smul_eq_mul, mul_one]
  rfl

variable [Finite G]

private theorem char_inv_of_commutative [IsMulCommutative G]
    (ρ : Representation ℂ G V) [IsIrreducible ρ] (g : G) :
    ρ.character g⁻¹ = conj (ρ.character g) := by
  have hd := IsIrreducible.finrank_eq_one_of_isMulCommutative ρ
  let χ : G →* ℂ :=
    { toFun := ρ.character
      map_one' := by rw [char_one, hd, Nat.cast_one]
      map_mul' := character_mul_of_finrank_one ρ hd }
  have hp : χ g ^ orderOf g = 1 := by rw [← map_pow, pow_orderOf_eq_one, map_one]
  have hn := Complex.norm_eq_one_of_pow_eq_one hp (orderOf_pos g).ne'
  have he : χ g * conj (χ g) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hn, one_pow, Complex.ofReal_one]
  have hc : χ g * χ g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one he) (hc.trans he.symm)

/-- Inversion in a finite group acts on complex characters by conjugation. -/
theorem character_inv (ρ : Representation ℂ G V) (g : G) :
    ρ.character g⁻¹ = conj (ρ.character g) := by
  let D := Subgroup.zpowers g
  let x : D := ⟨g, Subgroup.mem_zpowers g⟩
  refine character_induction (fun f : D → ℂ ↦ f x⁻¹ = conj (f x)) ?_ ?_ ?_
    (ρ.comp D.subtype)
  · exact (map_zero _).symm
  · intro f h hf hh
    rw [Pi.add_apply, Pi.add_apply, map_add, hf, hh]
  · intro W _ _ _ σ _
    exact char_inv_of_commutative σ x

/-- The regular character vanishes outside the identity. -/
theorem regular_character_eq_zero {g : G} (hg : g ≠ 1) :
    (leftRegular ℂ G).character g = 0 := by
  classical
  let : Fintype G := Fintype.ofFinite G
  rw [character, LinearMap.trace_eq_matrix_trace ℂ (MonoidAlgebra.basis G ℂ)]
  apply Finset.sum_eq_zero
  intro i _
  change LinearMap.toMatrix (MonoidAlgebra.basis G ℂ) (MonoidAlgebra.basis G ℂ)
    (ofMulAction ℂ G G g) i i = 0
  rw [LinearMap.toMatrix_apply, MonoidAlgebra.basis_apply, ofMulAction_single]
  change (MonoidAlgebra.single (g * i) (1 : ℂ)).coeff i = 0
  rw [MonoidAlgebra.coeff_single, Finsupp.single_apply,
    ite_eq_right (show i ≠ g * i from
      fun h ↦ hg (mul_right_cancel (h.symm.trans (one_mul i).symm)))]

/-- The degree of the regular character is the group order. -/
theorem regular_character_one (G : Type*) [Group G] [Finite G] :
    (leftRegular ℂ G).character 1 = Nat.card G := by
  rw [char_one, finrank_eq_nat_card_basis (MonoidAlgebra.basis G ℂ)]

end ProCGroups.FiniteGroups
