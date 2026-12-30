/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Completion.FiniteSeparation
public import Nyll.ProCGroups.FreeProC.Residual.ShortestRelations

/-!
# A first-return quotient for a shortest relation
-/

@[expose] public section

namespace ProCGroups.FreeProC.Residual

open FreeGroup hiding map_mul map_one map_inv
open Completion FiniteGroupClass

universe u

variable {X : Type u} {C : FiniteGroupClass.{u}} (hC : C.Formation)

/-- If a shortest relation in the completion exists, it makes a
first-return loop in some quotient belonging to the formation. -/
theorem exists_first_return_quotient {w : List (X × Bool)}
    (h : ShortestRelation (canonicalHom hC (FreeGroup X)) w) :
    ∃ (N : Subgroup (FreeGroup X)) (_ : N.Normal), C (FreeGroup X ⧸ N) ∧
      QuotientGroup.mk' N (mk w) = 1 ∧
      ∀ u v, w = u ++ v → u ≠ [] → v ≠ [] → QuotientGroup.mk' N (mk u) ≠ 1 := by
  let s := {u : List (X × Bool) | u ≠ [] ∧ ∃ v, w = u ++ v ∧ v ≠ []}
  have hs : s.Finite := by
    apply w.inits.finite_toSet.subset
    rintro u ⟨_, v, he, _⟩
    exact (List.mem_inits _ _).mpr ⟨v, he.symm⟩
  have hf : ∀ u ∈ s, canonicalHom hC (FreeGroup X) (mk u) ≠ 1 := by
    rintro u ⟨hu, v, he, hv⟩
    exact h.prefix_ne_one he hu hv
  obtain ⟨N, hn, hsep⟩ := exists_common_quotient hC _ hs hf
  have hm := (canonicalHom_eq_one_iff hC).mp h.relation N hn
  obtain ⟨hN, hn⟩ := hn
  refine ⟨N, hN, hn, (QuotientGroup.eq_one_iff _).mpr hm, ?_⟩
  intro u v e hu hv he
  exact hsep u ⟨hu, v, e, hv⟩ ((QuotientGroup.eq_one_iff _).mp he)

end ProCGroups.FreeProC.Residual
