/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.GroupAction.SubMulAction
public import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.IndexNormal

/-!
# Fixed points of finite solvable actions

At each step we pass to a normal subgroup of prime index and let a
Sylow subgroup act on its fixed set. This works whenever each nonempty
fixed set has cardinality prime to the group order.
-/

@[expose] public section

namespace ProCGroups.FiniteGroups

open MulAction

universe u v

/-- Every nontrivial finite solvable group has a normal subgroup of prime index. -/
theorem exists_normal_prime_index (A : Type u) [Group A] [Finite A] [Group.IsSolvable A]
    [Nontrivial A] : ∃ B : Subgroup A, B.Normal ∧ B.index.Prime := by
  have : Finite (Group.Abelianization A) :=
    Finite.of_surjective _ (Group.Abelianization.surjective_of A)
  have : Nontrivial (Group.Abelianization A) := by
    by_contra! h
    apply (Group.IsSolvable.commutator_lt_top_of_nontrivial A).ne
    rw [← Group.Abelianization.ker_of]
    exact top_unique fun _ _ ↦ MonoidHom.mem_ker.mpr (Subsingleton.elim _ _)
  obtain ⟨K, hK, _⟩ := (eq_top_or_exists_le_coatom
    (⊥ : Subgroup (Group.Abelianization A))).resolve_left bot_ne_top
  refine ⟨K.comap Group.Abelianization.of, inferInstance, ?_⟩
  rw [Subgroup.index_comap_of_surjective _ (Group.Abelianization.surjective_of A)]
  exact K.isCoatom_iff_index_prime.mp hK

private theorem fixedPoints_map_subtype (A : Type*) [Group A] (X : Type*) [MulAction A X]
    (B : Subgroup A) (D : Subgroup B) :
    fixedPoints (D.map B.subtype) X = fixedPoints D X := by
  ext x
  constructor
  · intro hx d
    exact hx ⟨d.val.val, ⟨d.val, d.property, rfl⟩⟩
  · rintro hx ⟨_, d, hd, rfl⟩
    exact hx ⟨d, hd⟩

private theorem exists_fixed_aux (n : ℕ) (A : Type u) [Group A] [Finite A]
    [Group.IsSolvable A] (hn : Nat.card A = n) (X : Type v) [MulAction A X] [Nonempty X]
    (h : ∀ B : Subgroup A, (fixedPoints B X).Nonempty →
      (Nat.card A).Coprime (Nat.card (fixedPoints B X))) :
    (fixedPoints A X).Nonempty := by
  induction n using Nat.strongRecOn generalizing A with
  | ind n ih =>
    cases subsingleton_or_nontrivial A with
    | inl hA =>
      obtain ⟨x⟩ := (inferInstance : Nonempty X)
      exact ⟨x, fun a ↦ by rw [Subsingleton.elim a 1, one_smul]⟩
    | inr hA =>
      obtain ⟨B, hB, hp⟩ := exists_normal_prime_index A
      have hlt : Nat.card B < n := by
        rw [← hn, ← B.card_mul_index]
        exact lt_mul_of_one_lt_right Nat.card_pos hp.one_lt
      have hne : (fixedPoints B X).Nonempty := by
        apply ih _ hlt B rfl
        intro D hD
        have eq := fixedPoints_map_subtype A X B D
        rw [← eq] at hD ⊢
        exact (h _ hD).coprime_dvd_left B.card_subgroup_dvd_card
      have : Fact B.index.Prime := ⟨hp⟩
      let S : Sylow B.index A := default
      have hd : ¬B.index ∣ Nat.card (fixedPoints B X) :=
        fun he ↦ hp.ne_one (Nat.eq_one_of_dvd_coprimes (h B hne) B.index_dvd_card he)
      obtain ⟨x, hx⟩ := S.isPGroup.nonempty_fixed_point_of_prime_not_dvd_card
        (fixedPoints B X) hd
      have hle : B ≤ stabilizer A x.val := fun b hb ↦ x.property ⟨b, hb⟩
      have hs : S.toSubgroup ≤ stabilizer A x.val := fun s hs ↦
        congrArg Subtype.val (hx ⟨s, hs⟩)
      have he : stabilizer A x.val = ⊤ := by
        rcases hle.eq_or_lt with he | he
        · exact (S.not_dvd_index (Subgroup.index_dvd_of_le (hs.trans_eq he.symm))).elim
        exact (Subgroup.isCoatom_of_index_prime hp).2 _ he
      exact ⟨x.val, fun a ↦ mem_stabilizer_iff.mp (he.symm ▸ Subgroup.mem_top a)⟩

/-- For a finite solvable group acting on a nonempty set, a common fixed
point exists if each nonempty subgroup fixed set has size coprime to
the order of the acting group. -/
theorem exists_fixed_of_coprime_fixedPoints (A : Type u) [Group A] [Finite A]
    [Group.IsSolvable A] (X : Type v) [MulAction A X] [Nonempty X]
    (h : ∀ B : Subgroup A, (fixedPoints B X).Nonempty →
      (Nat.card A).Coprime (Nat.card (fixedPoints B X))) :
    (fixedPoints A X).Nonempty :=
  exists_fixed_aux _ A rfl X h

end ProCGroups.FiniteGroups
