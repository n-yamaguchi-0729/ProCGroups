/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Order.ProfiniteIntegerOrder

/-!
# Classification of procyclic profinite groups

Ribes–Zalesskii, Theorem 2.7.2(a,c). Existence is realized as a quotient
of the completed integers. The isomorphism between two groups of the same
order is unique once the images of topological generators are fixed.
-/

@[expose] public section

namespace ProCGroups

open Completion Generation ProC Supernatural

variable {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  [IsTopologicalGroup G] [IsTopologicalGroup H] [CompactSpace G] [CompactSpace H]
  [T2Space G] [T2Space H] [TotallyDisconnectedSpace G] [TotallyDisconnectedSpace H]

/-- Groups of the same supernatural order with chosen topological generators
have a unique continuous isomorphism carrying one generator to the other. -/
theorem existsUnique_equiv_of_generators_of_order_eq {g : G} {h : H}
    (hg : TopologicallyGenerates ({g} : Set G)) (hh : TopologicallyGenerates ({h} : Set H))
    (ho : supernaturalOrder G = supernaturalOrder H) :
    ∃! e : G ≃ₜ* H, e g = h := by
  obtain ⟨e, he⟩ := hasCyclicOpenNormalBasis_multiplicative_proCInteger_allFinite
    |>.exists_equiv_of_order_eq (profinitePowerHom g) (profinitePowerHom h)
      (profinitePowerHom_surjective_of_generator hg)
      (profinitePowerHom_surjective_of_generator hh) ho
  have hex : e g = h := by
    have hm := he (Multiplicative.ofAdd 1)
    rwa [profinitePowerHom_one, profinitePowerHom_one] at hm
  refine ⟨e, hex, fun e' he' ↦ ?_⟩
  have hfg : (⟨e'.toMonoidHom, e'.continuous⟩ : G →ₜ* H) = ⟨e.toMonoidHom, e.continuous⟩ := by
    apply continuousMonoidHom_ext_of_topologicallyGenerates hg
    rintro x (rfl : x = g)
    exact he'.trans hex.symm
  exact ContinuousMulEquiv.ext fun x ↦ DFunLike.congr_fun hfg x

namespace ProC.HasCyclicOpenNormalBasis

/-- **Ribes–Zalesskii, Theorem 2.7.2(a), uniqueness.** Supernatural order
is a complete invariant of procyclic profinite groups. -/
theorem equiv_iff_order_eq (hG : HasCyclicOpenNormalBasis G)
    (hH : HasCyclicOpenNormalBasis H) :
    Nonempty (G ≃ₜ* H) ↔ supernaturalOrder G = supernaturalOrder H := by
  refine ⟨fun ⟨e⟩ ↦ supernaturalOrder_congr e, fun h ↦ ?_⟩
  obtain ⟨g, hg⟩ := hG.exists_generator
  obtain ⟨x, hx⟩ := hH.exists_generator
  obtain ⟨e, _, _⟩ := existsUnique_equiv_of_generators_of_order_eq hg hx h
  exact ⟨e⟩

/-- A procyclic group occurs as a continuous quotient of another exactly
when its order divides the order of the latter. -/
theorem exists_surjective_iff_order_le (hG : HasCyclicOpenNormalBasis G)
    (hH : HasCyclicOpenNormalBasis H) :
    (∃ f : G →ₜ* H, Function.Surjective f) ↔ supernaturalOrder H ≤ supernaturalOrder G := by
  refine ⟨fun ⟨f, hf⟩ ↦ supernaturalOrder_le_of_surjective f hf, fun hd ↦ ?_⟩
  have := hG.isMulCommutative
  obtain ⟨K, ⟨hc, he⟩, _⟩ := hG.existsUnique_closed_index hd
  have : IsClosed (K : Set G) := hc
  have := totallyDisconnectedSpace_quotient_closedNormal K hc
  obtain ⟨e⟩ := ((hG.quotient hc).equiv_iff_order_eq hH).mpr
    ((supernaturalOrder_quotient K).trans he)
  let f : (G ⧸ K) →ₜ* H := ⟨e.toMonoidHom, e.continuous⟩
  exact ⟨f.comp (ContinuousMonoidHom.quotientMk K),
    e.surjective.comp (QuotientGroup.mk'_surjective K)⟩

/-- The closed kernel of a quotient with prescribed procyclic target is
unique whenever the order of the target divides the order of the source. -/
theorem existsUnique_quotient_of_order_le (hG : HasCyclicOpenNormalBasis G)
    (hH : HasCyclicOpenNormalBasis H) (hd : supernaturalOrder H ≤ supernaturalOrder G) :
    letI := hG.isMulCommutative
    ∃! K : Subgroup G, IsClosed (K : Set G) ∧ Nonempty ((G ⧸ K) ≃ₜ* H) := by
  obtain ⟨f, hf⟩ := (hG.exists_surjective_iff_order_le hH).mpr hd
  exact hG.existsUnique_quotient f hf

/-- **Ribes–Zalesskii, Theorem 2.7.2(c).** Every procyclic group is a
quotient of the profinite integers by a unique closed subgroup. -/
theorem existsUnique_profiniteInteger_quotient (hG : HasCyclicOpenNormalBasis G) :
    ∃! K : Subgroup (Multiplicative ProfiniteInteger),
      IsClosed (K : Set (Multiplicative ProfiniteInteger)) ∧
      Nonempty (((Multiplicative ProfiniteInteger) ⧸ K) ≃ₜ* G) := by
  obtain ⟨f, hf⟩ := hG.exists_profiniteInteger_surjection
  exact hasCyclicOpenNormalBasis_multiplicative_proCInteger_allFinite.existsUnique_quotient f hf

end ProC.HasCyclicOpenNormalBasis

/-- **Ribes–Zalesskii, Theorem 2.7.2(a), existence.** For every
supernatural number there is a procyclic profinite group of that order,
realized as a quotient of the completed integers by a closed subgroup. -/
theorem exists_procyclic_quotient_of_order (n : Supernatural) :
    ∃ K : Subgroup (Multiplicative ProfiniteInteger),
      IsClosed (K : Set (Multiplicative ProfiniteInteger)) ∧
      HasCyclicOpenNormalBasis ((Multiplicative ProfiniteInteger) ⧸ K) ∧
      supernaturalOrder ((Multiplicative ProfiniteInteger) ⧸ K) = n := by
  have h := hasCyclicOpenNormalBasis_multiplicative_proCInteger_allFinite
  obtain ⟨K, ⟨hc, he⟩, _⟩ := h.existsUnique_closed_index
    (show n ≤ supernaturalOrder (Multiplicative ProfiniteInteger) by
      rw [supernaturalOrder_profiniteInteger]
      exact le_top)
  exact ⟨K, hc, h.quotient hc, (supernaturalOrder_quotient K).trans he⟩

end ProCGroups
