/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.NormalSubgroups.Accessible.Characterization
public import Mathlib.Order.Closure

/-!
# The least accessible overgroup

The intersection of the normal closure series defines a closure
operator on all subgroups. Its fixed points are exactly the accessible
subgroups, so accessibility is stable under arbitrary intersections.
-/

@[expose] public section

namespace ProCGroups.NormalSubgroups

open _root_.Subgroup Order Ordinal

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] {H : Subgroup G}

open ProC ProC.OpenNormalSubgroup

variable [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

/-- Accessibility as a closure operator on subgroups. -/
def accessibleClosure (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] : ClosureOperator (Subgroup G) where
  toFun K := iInf (normalClosureSeries K)
  monotone' := fun _ _ h ↦ iInf_mono (normalClosureSeries_mono h)
  le_closure' K := le_iInf (le_normalClosureSeries K)
  idempotent' K := isAccessible_iff_iInf_normalClosureSeries.mp
    ⟨ω, accessibleChain_normalClosureSeries K⟩
  IsClosed := IsAccessible
  isClosed_iff := isAccessible_iff_iInf_normalClosureSeries

/-- The normal closure series gives the least accessible overgroup. -/
theorem isLeast_accessibleClosure (H : Subgroup G) :
    IsLeast {K : Subgroup G | H ≤ K ∧ IsAccessible K} (accessibleClosure G H) :=
  ⟨⟨(accessibleClosure G).le_closure H, (accessibleClosure G).isClosed_closure H⟩,
    fun _ h ↦ (accessibleClosure G).closure_min h.1 h.2⟩

/-- **Ribes–Zalesskii, Proposition 8.3.5(a).** An arbitrary intersection
of accessible subgroups is accessible. -/
theorem isAccessible_iInf {ι : Sort*} {A : ι → Subgroup G} (h : ∀ i, IsAccessible (A i)) :
    IsAccessible (iInf A) := by
  apply (accessibleClosure G).isClosed_iff_closure_le.mpr
  exact le_iInf fun i ↦ (accessibleClosure G).closure_min (iInf_le _ i) (h i)

/-- Intersection of two accessible subgroups. -/
theorem IsAccessible.inf {K : Subgroup G} (h : IsAccessible H) (k : IsAccessible K) :
    IsAccessible (H ⊓ K) := by
  apply (accessibleClosure G).isClosed_iff_closure_le.mpr
  exact le_inf ((accessibleClosure G).closure_min inf_le_left h)
    ((accessibleClosure G).closure_min inf_le_right k)

end ProCGroups.NormalSubgroups
