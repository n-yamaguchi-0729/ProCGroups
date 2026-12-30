/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.StrongCompleteness.CommutatorWidth.CentralCorrections

/-!
# Lifting a representation by two commutator products

First lift the variable entries individually. If the resulting
discrepancy is in the central layer, correct it inside the two
products while leaving both tuples of fixed entries unchanged.
-/

@[expose] public section

namespace ProCGroups.CommutatorWidth

open scoped commutatorElement

universe u v

variable {G : Type u} [Group G] {Q : Type v} [Group Q] {m n : ℕ}

open Subgroup

variable {A B H L : Subgroup G}

/-- A representation by two commutator products, with variable
entries from `H` and prescribed right entries `x` and `y`. -/
def Represents (H : Subgroup G) (x : Fin m → G) (y : Fin n → G) (g : G) : Prop :=
  ∃ (a : Fin m → G) (b : Fin n → G), (∀ i, a i ∈ H) ∧ (∀ i, b i ∈ H) ∧
    word a x * word b y = g

variable {x : Fin m → G} {y : Fin n → G} {g : G}

/-- Lift entries, leaving an error in the kernel. -/
theorem Represents.lift_mod_ker {f : G →* Q}
    (h : Represents (H.map f) (f ∘ x) (f ∘ y) (f g)) :
    ∃ (a : Fin m → G) (b : Fin n → G), (∀ i, a i ∈ H) ∧ (∀ i, b i ∈ H) ∧
      (word a x * word b y)⁻¹ * g ∈ f.ker := by
  obtain ⟨u, v, hu, hv, he⟩ := h
  choose a ha ea using fun i ↦ mem_map.mp (hu i)
  choose b hb eb using fun i ↦ mem_map.mp (hv i)
  refine ⟨a, b, ha, hb, ?_⟩
  rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one, map_mul, map_word, map_word,
    show f ∘ a = u from funext ea, show f ∘ b = v from funext eb, he]

/-- Lift through the last layer of a lower central series. -/
theorem Represents.of_central_quotient [A.Normal] [B.Normal] [H.Normal]
    (hx : closure (Set.range x) = ⊤ ∨ H = ⊤) (hy : normalClosure (Set.range y) = H)
    (hb : B ≤ H) (he : ⁅B, H⁆ = A) (hc : A ≤ centralizer (H : Set G))
    (h : let q := QuotientGroup.mk' A
         Represents (H.map q) (q ∘ x) (q ∘ y) (q g)) :
    Represents H x y g := by
  obtain ⟨a, b, ha, hb', herr⟩ := h.lift_mod_ker
  rw [QuotientGroup.ker_mk'] at herr
  obtain ⟨c, d, hc', hd, he'⟩ := central_correction hx hy hb he hc herr
  have hys (i : Fin n) : y i ∈ H := hy ▸ subset_normalClosure (Set.mem_range_self i)
  have hal : A ≤ H := he.ge.trans (commutator_le_right _ _)
  refine ⟨a * c, b * d, fun i ↦ H.mul_mem (ha i) (hal (hc' i)),
    fun i ↦ H.mul_mem (hb' i) (hb (hd i)), ?_⟩
  rw [absorb_correction ha hb' hys hc' hd he hc, he', mul_inv_cancel_left]

end ProCGroups.CommutatorWidth
