/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.NormalSubgroups.Accessible.Chains

/-!
# Iterated closed normal closures

For H inside a closed subgroup M, its closed normal closure in M is
the intersection of all closed overgroups of H normalized by M. We
work with subgroups of the original group throughout the iteration.
-/

@[expose] public section

namespace ProCGroups.NormalSubgroups

open _root_.Subgroup Order Ordinal

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] {H : Subgroup G}

variable {M L : Subgroup G}

/-- The smallest closed subgroup containing H and normalized by M. -/
def closedNormalClosureIn (H M : Subgroup G) : Subgroup G :=
  ⨅ L : {L : Subgroup G // H ≤ L ∧ IsClosed (L : Set G) ∧ M ≤ normalizer (L : Set G)}, L.val

/-- Each closed normalized overgroup contains the relative closure. -/
theorem closedNormalClosureIn_le (h : H ≤ L) (hc : IsClosed (L : Set G))
    (hn : M ≤ normalizer (L : Set G)) : closedNormalClosureIn H M ≤ L := by
  unfold closedNormalClosureIn
  exact iInf_le_of_le ⟨L, h, hc, hn⟩ le_rfl

/-- The relative closure contains the original subgroup. -/
theorem le_closedNormalClosureIn (H M : Subgroup G) : H ≤ closedNormalClosureIn H M :=
  le_iInf fun L ↦ L.property.1

/-- The relative closure is closed in G. -/
theorem isClosed_closedNormalClosureIn (H M : Subgroup G) :
    IsClosed (closedNormalClosureIn H M : Set G) := by
  rw [closedNormalClosureIn, coe_iInf]
  exact isClosed_iInter fun L ↦ L.property.2.1

/-- The relative closure is normalized by M. -/
theorem le_normalizer_closedNormalClosureIn (H M : Subgroup G) :
    M ≤ normalizer (closedNormalClosureIn H M : Set G) :=
  le_trans (le_iInf fun L ↦ L.property.2.2) (iInf_normalizer_le_normalizer_iInf _)

/-- The relative closure is monotone in both arguments. -/
theorem closedNormalClosureIn_mono {H' M' : Subgroup G} (h : H ≤ H') (m : M ≤ M') :
    closedNormalClosureIn H M ≤ closedNormalClosureIn H' M' :=
  closedNormalClosureIn_le (h.trans (le_closedNormalClosureIn H' M'))
    (isClosed_closedNormalClosureIn H' M') (m.trans (le_normalizer_closedNormalClosureIn H' M'))

/-- The sequence of Ribes–Zalesskii, Theorem 8.3.2, starting at zero. -/
def normalClosureSeries (H : Subgroup G) : ℕ → Subgroup G
  | 0 => ⊤
  | n + 1 => closedNormalClosureIn H (normalClosureSeries H n)

/-- The initial term is the whole group. -/
theorem normalClosureSeries_zero (H : Subgroup G) : normalClosureSeries H 0 = ⊤ := rfl

/-- Each subsequent term is a relative closed normal closure. -/
theorem normalClosureSeries_succ (H : Subgroup G) (n : ℕ) :
    normalClosureSeries H (n + 1) = closedNormalClosureIn H (normalClosureSeries H n) := rfl

/-- Each term contains H. -/
theorem le_normalClosureSeries (H : Subgroup G) (n : ℕ) : H ≤ normalClosureSeries H n := by
  cases n with
  | zero => exact le_top
  | succ n => exact le_closedNormalClosureIn _ _

/-- Each term is closed. -/
theorem isClosed_normalClosureSeries (H : Subgroup G) (n : ℕ) :
    IsClosed (normalClosureSeries H n : Set G) := by
  cases n with
  | zero => exact isClosed_univ
  | succ n => exact isClosed_closedNormalClosureIn _ _

/-- The relative closures form a descending sequence. -/
theorem normalClosureSeries_antitone (H : Subgroup G) : Antitone (normalClosureSeries H) :=
  antitone_nat_of_succ_le fun n ↦ closedNormalClosureIn_le (le_normalClosureSeries H n)
    (isClosed_normalClosureSeries H n) le_normalizer

/-- At each step the next term is normal in the preceding one. -/
theorem normalClosureSeries_normal (H : Subgroup G) (n : ℕ) :
    ((normalClosureSeries H (n + 1)).subgroupOf (normalClosureSeries H n)).Normal :=
  normal_subgroupOf_of_le_normalizer (le_normalizer_closedNormalClosureIn H _)

/-- Passage to a smaller subgroup shrinks every term. -/
theorem normalClosureSeries_mono (h : H ≤ M) (n : ℕ) :
    normalClosureSeries H n ≤ normalClosureSeries M n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact closedNormalClosureIn_mono h ih

end ProCGroups.NormalSubgroups
