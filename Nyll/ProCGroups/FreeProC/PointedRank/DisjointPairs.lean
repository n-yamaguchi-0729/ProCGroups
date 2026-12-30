/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.Pointed.Interpolation

/-!
# Choosing disjoint pairs of points with equal image
-/

@[expose] public section

namespace ProCGroups.FreeProC

variable {X Y : Type*}

/-- If collisions occur outside any finite forbidden set, arbitrarily many
pairwise disjoint pairs can be chosen away from that set. -/
theorem exists_disjoint_pairs {f : X → Y}
    (h : ∀ s : Set X, s.Finite → ∃ x ∉ s, ∃ y ∉ s, x ≠ y ∧ f x = f y)
    {s : Set X} (hs : s.Finite) (I : Type*) [Finite I] :
    ∃ e : I × Bool ↪ X, (∀ p, e p ∉ s) ∧ ∀ i, f (e (i, false)) = f (e (i, true)) := by
  induction I using Finite.induction_empty_option with
  | @of_equiv α β a ih =>
    obtain ⟨e, he, hfe⟩ := ih
    exact ⟨(a.symm.prodCongr (Equiv.refl Bool)).toEmbedding.trans e, fun _ ↦ he _, fun _ ↦ hfe _⟩
  | h_empty =>
    exact ⟨⟨fun p ↦ PEmpty.elim p.1, fun p ↦ PEmpty.elim p.1⟩, fun p ↦ PEmpty.elim p.1,
      fun i ↦ PEmpty.elim i⟩
  | @h_option α _ ih =>
    obtain ⟨e, he, hfe⟩ := ih
    obtain ⟨x, hx, y, hy, hxy, hf⟩ := h _ (hs.union (Set.finite_range e))
    let d : Bool → X := fun b ↦ if b then y else x
    have hd : Function.Injective d := by
      rintro (_ | _) (_ | _) h
      · rfl
      · exact (hxy h).elim
      · exact (hxy h.symm).elim
      · rfl
    have hn (b : Bool) : d b ∉ s ∪ Set.range e := by cases b <;> assumption
    let g : Option α × Bool → X
      | (none, b) => d b
      | (some i, b) => e (i, b)
    have hi : Function.Injective g := by
      rintro ⟨(_ | i), b⟩ ⟨(_ | j), c⟩ h
      · exact Prod.ext rfl (hd h)
      · exact (hn b (Or.inr ⟨(j, c), h.symm⟩)).elim
      · exact (hn c (Or.inr ⟨(i, b), h⟩)).elim
      · exact congrArg (fun p : α × Bool ↦ (some p.1, p.2)) (e.injective h)
    refine ⟨⟨g, hi⟩, ?_, ?_⟩
    · rintro ⟨(_ | i), b⟩
      · exact fun hb ↦ hn b (Or.inl hb)
      · exact he (i, b)
    · rintro (_ | i)
      · exact hf
      · exact hfe i

end ProCGroups.FreeProC
