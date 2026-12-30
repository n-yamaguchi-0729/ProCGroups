/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.StrongCompleteness.CommutatorWidth.Products
public import Nyll.ProCGroups.ProC.OpenNormalSubgroups.Separation

/-!
# Uniform commutator width in profinite groups

A fixed bound can be checked exactly on the continuous finite
quotients, since the set of products of a fixed length is compact.
-/

@[expose] public section

namespace ProCGroups.CommutatorWidth

open scoped commutatorElement

universe u v

variable {G : Type u} [Group G] {Q : Type v} [Group Q] {m n : ℕ}

variable [TopologicalSpace G] [IsTopologicalGroup G]

/-- Ordered commutator products depend continuously on the entries. -/
theorem continuous_word (n : ℕ) :
    Continuous (fun z : (Fin n → G) × (Fin n → G) ↦ word z.1 z.2) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    have ht : Continuous (fun x : Fin (n + 1) → G ↦ Fin.tail x) :=
      continuous_pi fun i ↦ continuous_apply i.succ
    have h := ih.comp ((ht.comp continuous_fst).prodMk (ht.comp continuous_snd))
    simp only [word_succ, commutatorElement_def]
    exact (((((continuous_apply 0).comp continuous_fst).mul
      ((continuous_apply 0).comp continuous_snd)).mul
      ((continuous_apply 0).comp continuous_fst).inv).mul
      ((continuous_apply 0).comp continuous_snd).inv).mul h

variable [CompactSpace G] [T2Space G]

/-- Bounded commutator width implies closedness of the abstract
commutator subgroup. -/
theorem Bounded.isClosed (h : Bounded G n) : IsClosed (commutator G : Set G) := by
  have he : (commutator G : Set G) =
      Set.range (fun z : (Fin n → G) × (Fin n → G) ↦ word z.1 z.2) := by
    ext g
    constructor
    · intro hg
      obtain ⟨a, x, rfl⟩ := h g hg
      exact ⟨(a, x), rfl⟩
    · rintro ⟨⟨a, x⟩, rfl⟩
      exact word_mem (a := a) (x := x) (fun _ ↦ Subgroup.mem_top _) (fun _ ↦ Subgroup.mem_top _)
  rw [he]
  exact (isCompact_range (continuous_word _)).isClosed

/-- The commutator width of a profinite group is bounded by `n`
exactly when the widths in all its finite quotients are bounded by
`n`. This yields the implication used from Ribes–Zalesskii, Lemma
4.2.1, for the commutator word. -/
theorem bounded_iff_quotients [TotallyDisconnectedSpace G] :
    Bounded G n ↔ ∀ U : OpenNormalSubgroup G, Bounded (G ⧸ (U : Subgroup G)) n := by
  refine ⟨fun h U ↦ h.map _ (QuotientGroup.mk'_surjective _), ?_⟩
  intro h g hg
  have hc := (isCompact_range (continuous_word (G := G) n)).isClosed
  suffices g ∈ Set.range (fun z : (Fin n → G) × (Fin n → G) ↦ word z.1 z.2) by
    obtain ⟨⟨a, x⟩, he⟩ := this
    exact ⟨a, x, he⟩
  apply (mem_closed_iff_forall_openNormal_quotient hc).mpr
  intro U
  let q := QuotientGroup.mk' (U : Subgroup G)
  have hq : Function.Surjective q := QuotientGroup.mk'_surjective _
  have he : q g ∈ commutator (G ⧸ (U : Subgroup G)) :=
    map_commutator_of_surjective hq ▸ Subgroup.mem_map_of_mem q hg
  obtain ⟨a, x, hax⟩ := h U _ he
  choose b hb using fun i ↦ hq (a i)
  choose y hy using fun i ↦ hq (x i)
  refine ⟨word b y, ⟨(b, y), rfl⟩, (map_word q b y).trans ?_⟩
  rw [show q ∘ b = a from funext hb, show q ∘ y = x from funext hy]
  exact hax

end ProCGroups.CommutatorWidth
