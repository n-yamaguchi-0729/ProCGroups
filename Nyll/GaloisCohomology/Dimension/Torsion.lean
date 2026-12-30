/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.Dimension.OrderExponent
public import Nyll.ProCGroups.GroupTheory.PrimeTorsionCriterion

/-!
# Torsion as an obstruction to finite cohomological dimension

A finite subgroup whose order is divisible by p has infinite p-dimension.
Monotonicity for closed subgroups transfers the obstruction to the group.
-/

@[expose] public section

noncomputable section
universe u
open CategoryTheory TopRep AddCommGroup

namespace ContinuousCohomology

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

open ProCGroups

variable [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
variable {p : ℕ}

/-- An element of finite order divisible by p forces infinite p-dimension. -/
theorem pDimension_eq_top_of_dvd_orderOf [Fact p.Prime] {g : G}
    (hg : IsOfFinOrder g) (hp : p ∣ orderOf g) : pDimension G p = ⊤ := by
  have hf := hg.finite_zpowers
  have hc : IsClosed (Subgroup.zpowers g : Set G) := (Set.finite_coe_iff.mp hf).isClosed
  have h := pDimension_closedSubgroup_le (Subgroup.zpowers g) hc p
  rw [pDimension_eq_top_iff_dvd_card.mpr ((Nat.card_zpowers g).symm ▸ hp)] at h
  exact top_le_iff.mp h

/-- The p-th power equation has only the trivial solution in finite p-dimension. -/
theorem eq_one_of_pow_eq_one_of_pDimension_ne_top [Fact p.Prime]
    (hd : pDimension G p ≠ ⊤) {g : G} (hg : g ^ p = 1) : g = 1 := by
  by_contra hne
  exact hd (pDimension_eq_top_of_dvd_orderOf
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨p, (Fact.out : p.Prime).pos, hg⟩)
    (orderOf_eq_prime hg hne).symm.dvd)

/-- Finiteness at each prime suffices for torsion-freeness, without a uniform bound. -/
theorem isMulTorsionFree_of_pDimension_ne_top
    (h : ∀ p : ℕ, p.Prime → pDimension G p ≠ ⊤) : IsMulTorsionFree G := by
  apply isMulTorsionFree_of_prime_torsion_trivial
  intro p hp g hg
  have : Fact p.Prime := ⟨hp⟩
  exact eq_one_of_pow_eq_one_of_pDimension_ne_top (h p hp) hg

/-- A profinite group of finite cohomological dimension is torsion-free. -/
theorem isMulTorsionFree_of_dimension_ne_top (hd : dimension G ≠ ⊤) : IsMulTorsionFree G :=
  isMulTorsionFree_of_pDimension_ne_top fun p hp ↦
    ne_top_of_le_ne_top hd (le_iSup (fun q : Nat.Primes ↦ pDimension G q.val) ⟨p, hp⟩)

end ContinuousCohomology
