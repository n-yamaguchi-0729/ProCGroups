/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGroups.CyclicSylowCriterion

/-!
# The cyclic subgroup of index at most two

Conjugation on the fourth roots gives a bound on the index of a cyclic
normal subgroup of a 2-group with a unique involution.
-/

@[expose] public section

namespace ProCGroups.FiniteGroups

open _root_.Subgroup

variable {P : Type*} [Group P] [Finite P] {A : Subgroup P} [A.Normal] [IsCyclic A]

/-- The index of the centralizer of a normal cyclic subgroup is
bounded by the totient of the subgroup order. -/
theorem index_centralizer_le_totient (A : Subgroup P) [A.Normal] [IsCyclic A] :
    (centralizer (A : Set P)).index ≤ (Nat.card A).totient := by
  let f : P →* MulAut A := MulAut.conjNormal
  have hle : f.ker ≤ centralizer (A : Set P) := by
    intro g hg
    exact mem_centralizer_iff.mpr fun a ha ↦ (mul_inv_eq_iff_eq_mul.mp
      (show g * a * g⁻¹ = a from congrArg
        (fun e : MulAut A ↦ (e (⟨a, ha⟩ : A)).val) (show f g = 1 from hg))).symm
  apply le_trans (Nat.le_of_dvd f.ker.index_pos (index_dvd_of_le hle))
  rw [index_ker, ← IsCyclic.card_mulAut]
  exact f.range.card_le_card_group

/-- The centralizer of the fourth roots in a cyclic normal subgroup
has index at most two. -/
theorem index_centralizer_fourth_roots_le :
    (centralizer {x : P | x ∈ A ∧ x ^ 4 = 1}).index ≤ 2 := by
  let : CommGroup A := { mul_comm := fun _ _ ↦ mul_comm' _ _ }
  let B := (powMonoidHom (α := A) 4).ker.map A.subtype
  have he : (B : Set P) = {x | x ∈ A ∧ x ^ 4 = 1} := by
    ext x
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a.property, congrArg Subtype.val (show a ^ 4 = 1 from ha)⟩
    · rintro ⟨ha, hp⟩
      exact ⟨⟨x, ha⟩, Subtype.ext hp, rfl⟩
  have : B.Normal := by
    constructor
    intro x hx g
    rw [← SetLike.mem_coe, he] at hx ⊢
    exact ⟨Subgroup.Normal.conj_mem _ hx.1 _, (show (MulAut.conj g x) ^ 4 = 1 by
      rw [← map_pow, hx.2, map_one])⟩
  have : IsCyclic B := Subgroup.isCyclic_of_le (show B ≤ A from by
    rintro _ ⟨a, _, rfl⟩
    exact a.property)
  have hc : Nat.card B ∣ 4 := by
    unfold B
    rw [card_map_of_injective A.subtype_injective, IsCyclic.card_powMonoidHom_ker]
    exact Nat.gcd_dvd_right _ _
  rw [← he]
  apply le_trans (index_centralizer_le_totient B)
  change Nat.card B ∣ 2 ^ 2 at hc
  rcases (Nat.dvd_prime_pow Nat.prime_two).mp hc with ⟨k, hk, he'⟩
  rw [he']
  interval_cases k <;> decide

/-- A 2-group with at most one involution has a cyclic normal subgroup
of index at most two. -/
theorem HasCyclicPrimeTorsion.exists_cyclic_index_le_two
    (h : HasCyclicPrimeTorsion 2 P) (hP : IsPGroup 2 P) :
    ∃ A : Subgroup P, A.Normal ∧ IsCyclic A ∧ A.index ≤ 2 := by
  obtain ⟨B, hn, hb, hz⟩ := h.exists_selfCentralizing_cyclic hP
  refine ⟨B, hn, hb, ?_⟩
  exact (congrArg Subgroup.index (h.centralizer_fourth_roots hP hz)).ge.trans
    index_centralizer_fourth_roots_le

end ProCGroups.FiniteGroups
