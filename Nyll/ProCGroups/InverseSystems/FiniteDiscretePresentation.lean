/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.InverseSystems.ProfiniteSpace

/-!
# Profinite spaces and open equivalence relations

Ribes–Zalesskii, Theorem 1.1.12 and its preliminaries. An equivalence
relation with open classes is itself clopen in the product. The inverse
limit of the discrete quotients gives the finite discrete presentation
of a compact Hausdorff space with a clopen basis.
-/

@[expose] public section

namespace ProCGroups.InverseSystems

universe u

variable {X : Type u} [TopologicalSpace X]

/-- An equivalence relation is open in the product exactly when its
classes are all open. -/
theorem isOpen_relation_iff (R : Setoid X) :
    IsOpen {z : X × X | R z.1 z.2} ↔ ∀ x, IsOpen (Set.ofPred (R x)) := by
  constructor
  · exact fun h x ↦ h.preimage (continuous_const.prodMk continuous_id)
  · intro h
    apply isOpen_prod_iff.mpr
    intro x y hxy
    refine ⟨_, _, h x, h y, R.refl _, R.refl _, ?_⟩
    rintro ⟨a, b⟩ ⟨ha, hb⟩
    exact R.trans (R.symm ha) (R.trans hxy hb)

/-- Open equivalence relations are also closed as subsets of the product. -/
theorem isClopen_relation (R : Setoid X) (h : IsOpen {z : X × X | R z.1 z.2}) :
    IsClopen {z : X × X | R z.1 z.2} := by
  have ho := (isOpen_relation_iff R).mp h
  refine ⟨isOpen_compl_iff.mp (isOpen_prod_iff.mpr ?_), h⟩
  intro x y hxy
  refine ⟨_, _, ho x, ho y, R.refl _, R.refl _, ?_⟩
  rintro ⟨a, b⟩ ⟨ha, hb⟩ hab
  exact hxy (R.trans ha (R.trans hab (R.symm hb)))

/-- Existence of a presentation as an inverse limit of finite discrete
spaces over a directed partially ordered set. -/
def HasFiniteDiscretePresentation (X : Type u) [TopologicalSpace X] : Prop :=
  ∃ (I : Type u) (_ : PartialOrder I) (_ : Nonempty I) (_ : IsDirectedOrder I)
    (S : InverseSystem.{u, u} (I := I)), (∀ i, Finite (S.X i)) ∧
    (∀ i, DiscreteTopology (S.X i)) ∧ Nonempty (X ≃ₜ S.inverseLimit)

/-- **Ribes–Zalesskii, Theorem 1.1.12(a,b).** Characterization by compactness,
Hausdorffness and total disconnectedness. -/
theorem hasFiniteDiscretePresentation_iff :
    HasFiniteDiscretePresentation X ↔ CompactSpace X ∧ T2Space X ∧ TotallyDisconnectedSpace X := by
  constructor
  · rintro ⟨I, _, _, _, S, hf, hd, ⟨e⟩⟩
    have := S.t2Space_inverseLimit
    have := S.totallyDisconnectedSpace_inverseLimit
    exact ⟨e.symm.compactSpace, e.symm.t2Space, e.symm.totallyDisconnectedSpace⟩
  · rintro ⟨hc, ht, hd⟩
    refine ⟨OrderDual (DiscreteQuotient X), inferInstance, inferInstance, inferInstance,
      discreteQuotientSystem X, ?_, ?_, ⟨homeomorph_inverseLimit_discreteQuotientSystem X⟩⟩
    · intro i
      have h (Q : DiscreteQuotient X) : Finite Q := inferInstance
      exact h i
    · intro i
      have h (Q : DiscreteQuotient X) : DiscreteTopology Q := inferInstance
      exact h i

/-- **Ribes–Zalesskii, Theorem 1.1.12(a,c).** Characterization by compactness,
Hausdorffness and a clopen basis. -/
theorem hasFiniteDiscretePresentation_iff_clopen_basis :
    HasFiniteDiscretePresentation X ↔ CompactSpace X ∧ T2Space X ∧
      TopologicalSpace.IsTopologicalBasis {s : Set X | IsClopen s} := by
  rw [hasFiniteDiscretePresentation_iff]
  refine and_congr_right fun hc ↦ and_congr_right fun ht ↦ ?_
  exact ⟨fun hd ↦ isTopologicalBasis_isClopen, totallyDisconnectedSpace_of_t2_basis_clopen X⟩

end ProCGroups.InverseSystems
