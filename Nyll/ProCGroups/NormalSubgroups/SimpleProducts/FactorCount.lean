/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.NormalSubgroups.SimpleProducts.FactorCancellation
public import Nyll.ProCGroups.NormalSubgroups.SimpleProducts.InfiniteFactorCount

/-!
# Invariance of the number of finite simple factors

For finite products one can match isomorphic factors by successively
cancelling simple factors. For infinite products the topology recovers
the cardinal of the index set.
-/

@[expose] public section

namespace ProCGroups.NormalSubgroups.SimpleProduct

private theorem card_compl_singleton {ι : Type*} [Finite ι] (i : ι) :
    Nat.card ↥(({i} : Set ι)ᶜ) + 1 = Nat.card ι := by
  classical
  let := Fintype.ofFinite ι
  have h := Fintype.card_congr (Equiv.optionSubtypeNe i)
  rw [Fintype.card_option] at h
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact h

variable {ι κ : Type*} {S : ι → Type*} {T : κ → Type*}
  [∀ i, Group (S i)] [∀ j, Group (T j)]
  [∀ i, TopologicalSpace (S i)] [∀ j, TopologicalSpace (T j)]
  [∀ i, Finite (S i)] [∀ j, Finite (T j)]
  [∀ i, DiscreteTopology (S i)] [∀ j, DiscreteTopology (T j)]
  [∀ i, IsSimpleGroup (S i)] [∀ j, IsSimpleGroup (T j)]

/-- If one product has finitely many factors, the factors of the other
product can be matched bijectively with them, preserving isomorphism types. -/
theorem exists_factor_matching [Finite ι] (e : (∀ i, S i) ≃ₜ* ∀ j, T j) :
    ∃ a : ι ≃ κ, ∀ i, Nonempty (S i ≃* T (a i)) := by
  classical
  induction hn : Nat.card ι generalizing ι κ with
  | zero =>
    have : IsEmpty ι := (Nat.card_eq_zero.mp hn).resolve_right
      (fun h ↦ h.not_finite inferInstance)
    have : IsEmpty κ := by
      refine ⟨fun j ↦ ?_⟩
      obtain ⟨i, _⟩ := exists_matching_factor e.symm j
      exact isEmptyElim i
    exact ⟨⟨isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim⟩, isEmptyElim⟩
  | succ n ih =>
    obtain ⟨i⟩ := (Nat.card_pos_iff.mp (show 0 < Nat.card ι by rw [hn]; exact n.succ_pos)).1
    obtain ⟨j, hij, ⟨e'⟩⟩ := exists_matching_factor e i
    have hn' : Nat.card ↥(({i} : Set ι)ᶜ) = n :=
      Nat.succ.inj ((card_compl_singleton i).trans hn)
    obtain ⟨a, ha⟩ := ih e' hn'
    let a' : {k // k ≠ i} ≃ {l // l ≠ j} := a
    let b := (Equiv.optionSubtypeNe i).symm.trans
      ((Equiv.optionCongr a').trans (Equiv.optionSubtypeNe j))
    refine ⟨b, fun k ↦ ?_⟩
    obtain ⟨o, rfl⟩ := (Equiv.optionSubtypeNe i).surjective k
    unfold b
    rw [Equiv.trans_apply, Equiv.symm_apply_apply]
    cases o with
    | none => exact hij
    | some l => exact ha l

/-- **Ribes–Zalesskii, Lemma 8.2.4(e).** An isomorphism of profinite
products of finite simple groups gives a bijection of the index sets. -/
theorem index_equiv (e : (∀ i, S i) ≃ₜ* ∀ j, T j) : Nonempty (ι ≃ κ) := by
  cases finite_or_infinite ι with
  | inl h =>
    obtain ⟨a, _⟩ := exists_factor_matching e
    exact ⟨a⟩
  | inr h =>
    cases finite_or_infinite κ with
    | inl h' =>
      obtain ⟨a, _⟩ := exists_factor_matching e.symm
      exact ⟨a.symm⟩
    | inr h' => exact infinite_index_equiv e.toHomeomorph

end ProCGroups.NormalSubgroups.SimpleProduct
