/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGroups.FittingHeight.Supersolvable
public import Nyll.ProCGroups.StrongCompleteness.CommutatorWidth.FittingHeight
public import Nyll.ProCGroups.StrongCompleteness.CommutatorWidth.Criterion

/-!
# Strong completeness for bounded Fitting height

A fixed height bound on continuous finite quotients provides
uniform commutator width in each rank, including for open subgroups.
This proves Ribes–Zalesskii, Theorem 4.2.7.
-/

@[expose] public section

namespace ProCGroups

open FiniteGroupClass FiniteGroups ProC CommutatorWidth Generation FiniteGeneration

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] {n : ℕ}

/-- The same quantitative bound as for finite groups of bounded
Fitting height holds in their finitely generated inverse limits. -/
theorem commutatorWidth_of_fittingHeightLE
    (hG : HasOpenNormalBasisInClass (fittingHeightLE (n + 1)) G)
    {k : ℕ} {x : Fin k → G} (hx : TopologicallyGenerates (Set.range x)) :
    Bounded G (k + n * (2 * k)) :=
  bounded_of_finite_members (fittingHeightLE_formation _) hG hx
    (fun h _ hy ↦ bounded_of_fittingHeightLE h hy)

/-- Strong completeness with a prescribed bound on Fitting height
on a neighborhood basis of continuous finite quotients. -/
theorem isStronglyComplete_of_fittingHeightLE
    (hG : HasOpenNormalBasisInClass (fittingHeightLE n) G)
    (hg : TopologicallyFinitelyGenerated G) : IsStronglyComplete G := by
  have hu : HasOpenNormalBasisInClass (fittingHeightLE (n + 1)) G :=
    hG.mono fun h ↦ ⟨h.1, bot_unique ((lowerFittingSeries_antitone n.le_succ).trans h.2.le)⟩
  exact isStronglyComplete_of_width (fittingHeightLE_variety _) fittingHeightLE_to_solvable
    (fun k ↦ ⟨k + n * (2 * k), fun h _ hy ↦ bounded_of_fittingHeightLE h hy⟩) hu hg

/-- **Ribes–Zalesskii, Theorem 4.2.7.** If a topologically finitely
generated profinite group has a uniform bound on the length of
normal series with nilpotent factors in all its continuous finite
quotients, every abstract subgroup of finite index is open. -/
theorem isStronglyComplete_of_bounded_fittingHeight
    (hg : TopologicallyFinitelyGenerated G)
    (h : ∃ n, ∀ U : OpenNormalSubgroup G, fittingHeightLE n (G ⧸ (U : Subgroup G))) :
    IsStronglyComplete G := by
  obtain ⟨n, hn⟩ := h
  apply isStronglyComplete_of_fittingHeightLE (n := n) _ hg
  intro W ho h1
  obtain ⟨U, hu⟩ := exists_openNormalSubgroup_sub_open_nhds_of_one ho h1
  exact ⟨U, hu, hn U⟩

/-- In particular every finitely generated prosupersolvable group
is strongly complete. -/
theorem isStronglyComplete_of_prosupersolvable (hG : HasOpenNormalBasisInClass supersolvable G)
    (hg : TopologicallyFinitelyGenerated G) : IsStronglyComplete G := by
  apply isStronglyComplete_of_fittingHeightLE (n := 2) _ hg
  apply hG.mono
  rintro Q _ ⟨hf, hs⟩
  exact hs.fittingHeightLE

end ProCGroups
