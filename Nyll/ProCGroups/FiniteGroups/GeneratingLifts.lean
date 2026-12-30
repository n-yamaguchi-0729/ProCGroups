/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Gaschütz's lemma for finite groups

Count the lifts of a tuple by the subgroup they generate. The number
of lifts lying in a given subgroup is independent of the generating
tuple downstairs. Induction on the subgroup lattice then shows the same
for lifts generating that precise subgroup.

This is the finite case of Ribes–Zalesskii, Proposition 2.5.4.
-/

@[expose] public section

open Set

namespace ProCGroups.FiniteGroups

/-- On a finite poset the number of points in each fibre is determined
by the counts in the principal lower sets. -/
private theorem card_fiber_eq_of_card_le_eq {α P : Type*} [PartialOrder P]
    [Finite P] [DecidableLE P] [DecidableEq P]
    (f : α → P) (s t : Finset α)
    (h : ∀ k, (s.filter fun x ↦ f x ≤ k).card = (t.filter fun x ↦ f x ≤ k).card) (k : P) :
    (s.filter fun x ↦ f x = k).card = (t.filter fun x ↦ f x = k).card := by
  classical
  let := Fintype.ofFinite P
  induction k using WellFoundedLT.induction with
  | ind k ih =>
    let D := Finset.univ.filter fun a : P ↦ a ≤ k
    have hk : k ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
    have count (u : Finset α) :
        (u.filter fun x ↦ f x ≤ k).card =
          ∑ a ∈ D, (u.filter fun x ↦ f x = a).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := D) (fun x hx ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩)]
      refine Finset.sum_congr rfl fun a ha ↦ congrArg Finset.card ?_
      ext x
      simp only [Finset.mem_filter]
      exact ⟨fun hx ↦ ⟨hx.1.1, hx.2⟩,
        fun hx ↦ ⟨⟨hx.1, hx.2.le.trans (Finset.mem_filter.mp ha).2⟩, hx.2⟩⟩
    have he : (∑ a ∈ D.erase k, (s.filter fun x ↦ f x = a).card) =
        ∑ a ∈ D.erase k, (t.filter fun x ↦ f x = a).card := by
      refine Finset.sum_congr rfl fun a ha ↦ ih a ?_
      obtain ⟨hne, ha⟩ := Finset.mem_erase.mp ha
      exact lt_of_le_of_ne (Finset.mem_filter.mp ha).2 hne
    have hm := h k
    rw [count, count, ← Finset.sum_erase_add _ _ hk, ← Finset.sum_erase_add D
      (fun a ↦ (t.filter fun x ↦ f x = a).card) hk, he] at hm
    exact Nat.add_left_cancel hm

variable {G H ι : Type*} [Group G] [Group H]

private theorem exists_lift_in_subgroup (φ : G →* H) {y : ι → H}
    (hy : Subgroup.closure (range y) = ⊤)
    (L : Subgroup G) (a : ι → G) (ha : φ ∘ a = y) (hL : Subgroup.closure (range a) ≤ L)
    (z : ι → H) : ∃ b : ι → G, φ ∘ b = z ∧ ∀ i, b i ∈ L := by
  have htop : L.map φ = ⊤ := by
    apply top_unique
    rw [← hy, ← ha, Set.range_comp, ← MonoidHom.map_closure]
    exact Subgroup.map_mono hL
  have h (i : ι) : ∃ g, g ∈ L ∧ φ g = z i :=
    show z i ∈ L.map φ from htop.symm ▸ (Subgroup.mem_top (z i))
  choose b hb hb' using h
  exact ⟨b, funext hb', hb⟩

variable [Finite ι] [Finite G]

/-- A generating tuple downstairs has as many lifts generating a specified
subgroup as any other generating tuple of the same length. -/
theorem card_generating_lifts_eq (φ : G →* H) {y z : ι → H}
    (hy : Subgroup.closure (range y) = ⊤) (hz : Subgroup.closure (range z) = ⊤)
    (L : Subgroup G) :
    Nat.card {x : ι → G // φ ∘ x = y ∧ Subgroup.closure (range x) = L} =
      Nat.card {x : ι → G // φ ∘ x = z ∧ Subgroup.closure (range x) = L} := by
  classical
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite G
  have : Finite (Subgroup G) := Finite.of_injective (fun S : Subgroup G ↦ (S : Set G))
    SetLike.coe_injective
  let lifts (v : ι → H) := Finset.univ.filter fun x : ι → G ↦ φ ∘ x = v
  let span (x : ι → G) := Subgroup.closure (range x)
  let within (v : ι → H) (K : Subgroup G) := (lifts v).filter fun x ↦ span x ≤ K
  have mem (x : ι → G) (v : ι → H) (K : Subgroup G) :
      x ∈ within v K ↔ φ ∘ x = v ∧ ∀ i, x i ∈ K := by
    simp only [Subgroup.closure_le, range_subset_iff, SetLike.mem_coe, Finset.mem_filter,
      Finset.mem_univ, true_and, within, lifts, span]
  have le (v w : ι → H) (hv : Subgroup.closure (range v) = ⊤) (K : Subgroup G) :
      (within v K).card ≤ (within w K).card := by
    by_cases h : (within v K).Nonempty
    · obtain ⟨a, ha⟩ := h
      obtain ⟨haφ, haK⟩ := (mem a v K).mp ha
      obtain ⟨b, hbφ, hbK⟩ := exists_lift_in_subgroup φ hv K a haφ
        (Finset.mem_filter.mp ha).2 w
      let translate (x : ι → G) (i : ι) := b i * (a i)⁻¹ * x i
      refine Finset.card_le_card_of_injOn translate ?_ ?_
      · intro x hx
        obtain ⟨hxφ, hxK⟩ := (mem x v K).mp hx
        refine (mem _ _ _).mpr ⟨funext fun i ↦ ?_, fun i ↦
          K.mul_mem (K.mul_mem (hbK i) (K.inv_mem (haK i))) (hxK i)⟩
        change φ (b i * (a i)⁻¹ * x i) = w i
        rw [map_mul, map_mul, map_inv, show φ (b i) = w i from congrFun hbφ i,
          show φ (a i) = v i from congrFun haφ i, show φ (x i) = v i from congrFun hxφ i,
          inv_mul_cancel_right]
      · exact fun _ _ _ _ he ↦ funext fun i ↦ mul_left_cancel (congrFun he i)
    · rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty]
      exact Nat.zero_le _
  have he := card_fiber_eq_of_card_le_eq span (lifts y) (lifts z)
    (fun K ↦ le_antisymm (le y z hy K) (le z y hz K)) L
  simpa [Nat.card_eq_fintype_card, Fintype.card_subtype, lifts, span, Finset.filter_filter] using he

/-- **Gaschütz's lemma.** If a finite group can be generated by a tuple
indexed by `ι`, any generating tuple of its quotient with those indices
lifts to a generating tuple. -/
theorem exists_generating_lift (φ : G →* H) (hφ : Function.Surjective φ)
    (hG : ∃ x : ι → G, Subgroup.closure (range x) = ⊤)
    (y : ι → H) (hy : Subgroup.closure (range y) = ⊤) :
    ∃ x : ι → G, φ ∘ x = y ∧ Subgroup.closure (range x) = ⊤ := by
  obtain ⟨a, ha⟩ := hG
  have hz : Subgroup.closure (range (φ ∘ a)) = ⊤ := by
    rw [Set.range_comp, ← MonoidHom.map_closure, ha, Subgroup.map_top,
      MonoidHom.range_eq_top.mpr hφ]
  have hpos : 0 < Nat.card {x : ι → G //
      φ ∘ x = φ ∘ a ∧ Subgroup.closure (range x) = ⊤} :=
    Nat.card_pos_iff.mpr ⟨⟨⟨a, rfl, ha⟩⟩, inferInstance⟩
  rw [card_generating_lifts_eq φ hz hy] at hpos
  obtain ⟨⟨x, hx⟩⟩ := (Nat.card_pos_iff.mp hpos).1
  exact ⟨x, hx⟩

end ProCGroups.FiniteGroups
