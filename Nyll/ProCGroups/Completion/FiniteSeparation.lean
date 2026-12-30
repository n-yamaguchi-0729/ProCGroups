/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Completion.Closure

/-!
# Separating finite families by a common quotient
-/

@[expose] public section

namespace ProCGroups.Completion

open FiniteGroupClass ProC

universe u

variable {C : FiniteGroupClass.{u}} (hC : C.Formation)
    {G : Type u} [Group G]

/-- An element dies in the completion precisely when it belongs to
every normal subgroup whose quotient lies in the formation. -/
theorem canonicalHom_eq_one_iff {x : G} :
    canonicalHom hC G x = 1 ↔
      ∀ N : Subgroup G, hC.quotients.contains N → x ∈ N := by
  rw [← MonoidHom.mem_ker, ker_canonicalHom, Topologies.QuotientFormation.proCClosure,
    Subgroup.mem_sInf]
  constructor
  · exact fun hx N hN ↦ hx N ⟨⟨N, hN, le_rfl⟩, bot_le⟩
  · rintro hx K ⟨⟨N, hn, hle⟩, _⟩
    exact hle (hx N hn)

/-- Finitely many elements surviving in the completion survive together
in a single finite quotient in the formation. -/
theorem exists_common_quotient {J : Type*} (f : J → G)
    {s : Set J} (hs : s.Finite) (hf : ∀ j ∈ s, canonicalHom hC G (f j) ≠ 1) :
    ∃ N : Subgroup G, hC.quotients.contains N ∧ ∀ j ∈ s, f j ∉ N := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨⊤, hC.quotients.top_mem, fun _ hj ↦ hj.elim⟩
  | @insert i s _ _ ih =>
    obtain ⟨N, hn, hns⟩ := ih fun j hj ↦ hf j (Set.mem_insert_of_mem _ hj)
    have hi := hf i (Set.mem_insert _ _)
    rw [Ne, canonicalHom_eq_one_iff] at hi
    push Not at hi
    obtain ⟨K, hk, hi⟩ := hi
    refine ⟨N ⊓ K, hC.quotients.inf_closed hn hk, ?_⟩
    rintro j (rfl | hj) h
    · exact hi h.2
    · exact hns j hj h.1

end ProCGroups.Completion
