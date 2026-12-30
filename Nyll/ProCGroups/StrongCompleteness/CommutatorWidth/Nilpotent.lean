/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.StrongCompleteness.CommutatorWidth.Lifting
public import Mathlib.GroupTheory.Nilpotent

/-!
# Uniform commutator width for nilpotent groups and normal subgroups

The relative and absolute cases share the same induction on the
nilpotency class. When the normal subgroup is all of the group,
the last central layer commutes with every element, so only one
tuple of generators is required.
-/

@[expose] public section

namespace ProCGroups.CommutatorWidth

open scoped commutatorElement

universe u v

variable {G : Type u} [Group G] {Q : Type v} [Group Q] {m n : ℕ}

open Subgroup

variable {A B H L : Subgroup G}

private theorem represents_of_class [hH : H.Normal] {c : ℕ}
    (hc : H.lowerCentralSeries (c + 1) = ⊥) {x : Fin m → G} {y : Fin n → G}
    (hx : closure (Set.range x) = ⊤ ∨ H = ⊤) (hy : normalClosure (Set.range y) = H)
    {g : G} (hg : g ∈ ⁅H, (⊤ : Subgroup G)⁆) : Represents H x y g := by
  induction c generalizing G with
  | zero =>
    have hz : H ≤ centralizer (H : Set G) := commutator_eq_bot_iff_le_centralizer.mp hc
    obtain ⟨a, ha, he⟩ := relative_of_central_layer hx le_rfl hz hg
    exact ⟨a, 1, ha, fun _ ↦ H.one_mem, by rw [word_one, mul_one, he]⟩
  | succ c ih =>
    let B := H.lowerCentralSeries c
    let A := H.lowerCentralSeries (c + 1)
    have hb : B ≤ H := H.lowerCentralSeries_antitone (Nat.zero_le c)
    have hz : A ≤ centralizer (H : Set G) := commutator_eq_bot_iff_le_centralizer.mp hc
    apply Represents.of_central_quotient hx hy hb (show ⁅B, H⁆ = A from rfl) hz
    let q := QuotientGroup.mk' A
    have hq : Function.Surjective q := QuotientGroup.mk'_surjective _
    have := hH.map q hq
    have hd : (H.map q).lowerCentralSeries (c + 1) = ⊥ := by
      rw [← map_lowerCentralSeries, Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
    apply ih hd
    · rcases hx with hx | hx
      · left
        rw [Set.range_comp, ← MonoidHom.map_closure, hx, map_top_of_surjective _ hq]
      · exact Or.inr ((congrArg (Subgroup.map q) hx).trans (map_top_of_surjective _ hq))
    · rw [Set.range_comp, ← map_normalClosure _ q hq, hy]
    · have h := mem_map_of_mem q hg
      rwa [map_commutator, map_top_of_surjective _ hq] at h

/-- **Ribes–Zalesskii, Proposition 4.2.9(b).** With a nilpotent
normal subgroup, one product indexed by generators of the ambient
group and one by normal generators of the subgroup suffice. -/
theorem relative_of_nilpotent [H.Normal] [Group.IsNilpotent H]
    {x : Fin m → G} {y : Fin n → G} (hx : closure (Set.range x) = ⊤)
    (hy : normalClosure (Set.range y) = H) {g : G} (hg : g ∈ ⁅H, (⊤ : Subgroup G)⁆) :
    Represents H x y g := by
  obtain ⟨c, hc⟩ := H.isNilpotent_iff_lowerCentralSeries.mp inferInstance
  have hd := bot_unique ((H.lowerCentralSeries_antitone c.le_succ).trans hc.le)
  exact represents_of_class hd (Or.inl hx) hy hg

/-- **Ribes–Zalesskii, Proposition 4.2.9(c).** Every element of
the derived subgroup of a nilpotent group can be written as one
commutator per prescribed generator, in the prescribed order. -/
theorem word_of_nilpotent [Group.IsNilpotent G] {x : Fin n → G}
    (hx : closure (Set.range x) = ⊤) {g : G} (hg : g ∈ _root_.commutator G) :
    ∃ a : Fin n → G, word a x = g := by
  obtain ⟨c, hc⟩ := nilpotent_iff_lowerCentralSeries.mp (inferInstance : Group.IsNilpotent G)
  have hd := bot_unique (((⊤ : Subgroup G).lowerCentralSeries_antitone c.le_succ).trans hc.le)
  have hn := top_unique (hx.ge.trans closure_le_normalClosure)
  obtain ⟨a, b, _, _, he⟩ := represents_of_class (x := (1 : Fin 0 → G))
    hd (Or.inr rfl) hn hg
  exact ⟨b, by rwa [word_zero, one_mul] at he⟩

/-- The width bound for a nilpotent group is the number of generators. -/
theorem bounded_of_nilpotent [Group.IsNilpotent G] {x : Fin n → G}
    (hx : closure (Set.range x) = ⊤) : Bounded G n := by
  intro g hg
  obtain ⟨a, he⟩ := word_of_nilpotent hx hg
  exact ⟨a, x, he⟩

end ProCGroups.CommutatorWidth
