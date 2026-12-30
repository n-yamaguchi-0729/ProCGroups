/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.StrongCompleteness.CommutatorWidth.AbelianLayers

/-!
# Correcting the last nontrivial lower central layer

For `A = [B,H]` central in `H`, commutators with normal generators
of `H` cover `A` modulo `[A,G]`. Both families of corrections
centralize the original entries.
-/

@[expose] public section

namespace ProCGroups.CommutatorWidth

open scoped commutatorElement

universe u v

variable {G : Type u} [Group G] {Q : Type v} [Group Q] {m n : ℕ}

open Subgroup

variable {A B H L : Subgroup G}

variable {x : Fin m → G} {y : Fin n → G}

/-- The correction on the last layer is one product with the
ambient generators and one with the normal generators. -/
theorem central_correction [A.Normal] [B.Normal]
    (hx : closure (Set.range x) = ⊤ ∨ H = ⊤) (hy : normalClosure (Set.range y) = H)
    (hb : B ≤ H) (he : ⁅B, H⁆ = A) (hc : A ≤ centralizer (H : Set G))
    {g : G} (hg : g ∈ A) :
    ∃ (a : Fin m → G) (b : Fin n → G), (∀ i, a i ∈ A) ∧ (∀ i, b i ∈ B) ∧
      word a x * word b y = g := by
  have ha : A ≤ H := he.ge.trans ((commutator_le_left _ _).trans hb)
  have hys (i : Fin n) : y i ∈ H := hy ▸ subset_normalClosure (Set.mem_range_self i)
  have hbc : ∀ b ∈ B, ∀ i, ⁅b, y i⁆ ∈ centralizer (B : Set G) := fun _ h i ↦
    centralizer_le hb (hc (he ▸ commutator_mem_commutator h (hys i)))
  let J := (wordHom B y hbc).range
  let L := ⁅A, (⊤ : Subgroup G)⁆ ⊔ J
  have hj : J ≤ A := by
    intro z hz
    obtain ⟨b, h, rfl⟩ := mem_wordHom_range.mp hz
    exact he ▸ word_mem h hys
  have : L.Normal := normal_of_commutator_le le_sup_left
    (sup_le (commutator_le_left A ⊤) hj)
  have hl : A ≤ L := by
    rw [← he, ← hy]
    apply commutator_normalClosure_le
    rintro b h _ ⟨i, rfl⟩
    exact (show J ≤ L from le_sup_right) (mem_wordHom_of_generator h i)
  obtain ⟨u, hu, v, hv, rfl⟩ := mem_sup_of_normal_left.mp (hl hg)
  obtain ⟨a, h₁, rfl⟩ := relative_of_central_layer hx ha hc hu
  obtain ⟨b, h₂, rfl⟩ := mem_wordHom_range.mp hv
  exact ⟨a, b, h₁, h₂, rfl⟩

/-- The two corrections can be absorbed without increasing the
number of commutators. -/
theorem absorb_correction [H.Normal] [A.Normal] {a c : Fin m → G} {b d : Fin n → G}
    (ha : ∀ i, a i ∈ H) (hb : ∀ i, b i ∈ H) (hy : ∀ i, y i ∈ H)
    (hc : ∀ i, c i ∈ A) (hd : ∀ i, d i ∈ B) (he : ⁅B, H⁆ = A)
    (hz : A ≤ centralizer (H : Set G)) :
    word (a * c) x * word (b * d) y =
      word a x * word b y * (word c x * word d y) := by
  have h : Commute (word b y) (word c x) :=
    mem_centralizer_iff.mp (hz (word_mem_normal hc _)) _ (word_mem_normal hb y)
  rw [word_mul ha (fun i ↦ hz (commutator_le_left A ⊤
      (commutator_mem_commutator (hc i) (mem_top _)))),
    word_mul hb (fun i ↦ hz (he ▸ commutator_mem_commutator (hd i) (hy i))),
    h.mul_mul_mul_comm]

end ProCGroups.CommutatorWidth
