/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Order.FiniteIndex
public import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Countability and index in compact groups

The Baire category theorem applies to the closed cosets of a subgroup.
Thus even countable index implies openness. Taking the trivial subgroup
gives the cardinality dichotomy of Ribes–Zalesskii, Proposition 2.3.1.
-/

@[expose] public section

namespace ProCGroups

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G]

/-- **Ribes–Zalesskii, Proposition 2.3.1(a).** Countably many closed
sets with empty interiors cannot cover a profinite group. -/
theorem iUnion_ne_univ_of_empty_interiors {ι : Type*} [Countable ι] {C : ι → Set G}
    (hc : ∀ i, IsClosed (C i)) (he : ∀ i, interior (C i) = ∅) : ⋃ i, C i ≠ Set.univ := by
  intro h
  obtain ⟨i, x, hx⟩ := nonempty_interior_of_iUnion_of_closed hc h
  exact Set.notMem_empty x (he i ▸ hx)

variable [IsTopologicalGroup G]

omit [T2Space G] in
/-- A closed subgroup of a compact group has countably many
cosets precisely when it is open. -/
theorem countable_quotient_iff_isOpen {H : Subgroup G} (hc : IsClosed (H : Set G)) :
    Countable (G ⧸ H) ↔ IsOpen (H : Set G) := by
  constructor
  · intro h
    have : IsClosed (H : Set G) := hc
    let C (q : G ⧸ H) := (QuotientGroup.mk : G → G ⧸ H) ⁻¹' {q}
    have hclosed (q) : IsClosed (C q) := isClosed_singleton.preimage QuotientGroup.continuous_mk
    have he : ⋃ q, C q = Set.univ := Set.iUnion_eq_univ_iff.mpr fun x ↦ ⟨x, rfl⟩
    obtain ⟨q, x, hx⟩ := nonempty_interior_of_iUnion_of_closed hclosed he
    have hxq : (x : G ⧸ H) = q := interior_subset hx
    apply Subgroup.isOpen_of_mem_nhds H (g := 1)
    apply Filter.mem_of_superset ((isOpen_interior.preimage (continuous_const_mul x)).mem_nhds
      (show x * 1 ∈ interior (C q) from (mul_one x).symm ▸ hx))
    intro y hy
    have hyq : (↑(x * y) : G ⧸ H) = q := interior_subset hy
    change y ∈ H
    simpa only [inv_mul_cancel_left] using QuotientGroup.eq.mp (hxq.trans hyq.symm)
  · intro ho
    have := H.quotient_finite_of_isOpen ho
    infer_instance

/-- **Ribes–Zalesskii, Proposition 2.3.1(b).** A compact Hausdorff
topological group is finite or uncountable. -/
theorem finite_or_uncountable (G : Type*) [Group G] [TopologicalSpace G]
    [CompactSpace G] [T2Space G] [IsTopologicalGroup G] : Finite G ∨ Uncountable G := by
  by_cases h : Countable G
  · left
    have ho := (countable_quotient_iff_isOpen (H := (⊥ : Subgroup G))
      isClosed_singleton).mp inferInstance
    have := (⊥ : Subgroup G).quotient_finite_of_isOpen ho
    exact Finite.of_injective (QuotientGroup.mk' (⊥ : Subgroup G))
      ((MonoidHom.ker_eq_bot_iff _).mp (QuotientGroup.ker_mk' _))
  · exact Or.inr (not_countable_iff.mp h)

end ProCGroups
