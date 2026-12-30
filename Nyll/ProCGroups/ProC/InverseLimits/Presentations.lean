/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.InverseSystems.ProjectionRangeGroups
public import Nyll.ProCGroups.ProC.InverseLimits.Limits

/-!
# Presentations as limits of surjective inverse systems in a finite group class

We use the definition from the start of §2.1 of Ribes–Zalesskii,
allowing classes which are not closed under quotients. For subgroup-closed
classes, one may drop surjectivity by restricting to the projection images.
-/

@[expose] public section

namespace ProCGroups.ProC

open InverseSystems

universe u

/-- A presentation as a topological group by a surjective system
of finite discrete groups belonging to C. -/
def HasProCPresentation (C : FiniteGroupClass.{u}) (G : Type u)
    [Group G] [TopologicalSpace G] : Prop :=
  ∃ (I : Type u) (_ : PartialOrder I) (_ : Nonempty I) (_ : IsDirectedOrder I)
    (S : InverseSystem.{u, u} (I := I)) (_ : ∀ i, Group (S.X i)) (_ : IsGroupSystem S),
    (∀ i, DiscreteTopology (S.X i)) ∧ (∀ i, C (S.X i)) ∧
    (∀ {i j : I} (h : i ≤ j), Function.Surjective (S.map h)) ∧
    Nonempty (G ≃ₜ* S.inverseLimit)

namespace HasProCPresentation

variable {C : FiniteGroupClass.{u}}

/-- In a subgroup-closed class, any directed system of finite discrete
members, without conditions on its transition maps, gives a pro-C group. -/
theorem of_subgroupClosed {I : Type u} [PartialOrder I] [Nonempty I] [IsDirectedOrder I]
    (hC : C.SubgroupClosed) (S : InverseSystem.{u, u} (I := I))
    [∀ i, Group (S.X i)] [IsGroupSystem S] [∀ i, DiscreteTopology (S.X i)]
    (hS : ∀ i, C (S.X i)) : HasProCPresentation C S.inverseLimit := by
  refine ⟨I, inferInstance, inferInstance, inferInstance, S.projectionRangeSystem,
    inferInstance, inferInstance, ?_, ?_, S.surjective_projectionRangeSystem_map,
    ⟨S.projectionRangeEquiv⟩⟩
  · exact fun i ↦ inferInstanceAs (DiscreteTopology (S.groupProjection i).toMonoidHom.range)
  · exact fun i ↦ hC (S.groupProjection i).toMonoidHom.range (hS i)

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- A pro-C presentation implies profiniteness even without closure hypotheses. -/
theorem profinite (h : HasProCPresentation C G) :
    CompactSpace G ∧ T2Space G ∧ TotallyDisconnectedSpace G := by
  obtain ⟨I, _, _, _, S, _, _, hd, hc, _, ⟨e⟩⟩ := h
  have : ∀ i, Finite (S.X i) := fun i ↦ C.finite (hc i)
  have := S.t2Space_inverseLimit
  have := S.totallyDisconnectedSpace_inverseLimit
  exact ⟨e.symm.toHomeomorph.compactSpace, e.symm.toHomeomorph.t2Space,
    e.symm.toHomeomorph.totallyDisconnectedSpace⟩

/-- For a quotient-closed class, a pro-C presentation implies that the
open normal subgroups with quotients in C form a basis. -/
theorem basis [IsTopologicalGroup G] (h : HasProCPresentation C G)
    (hC : C.QuotientClosed) : HasOpenNormalBasisInClass C G := by
  obtain ⟨I, _, _, _, S, _, _, hd, hc, _, ⟨e⟩⟩ := h
  have : ∀ i, Finite (S.X i) := fun i ↦ C.finite (hc i)
  have hX : ∀ i, HasOpenNormalBasisInClass C (S.X i) :=
    fun i ↦ HasOpenNormalBasisInClass.of_finite_discrete hC (hc i)
  exact (inverseLimit S C.isomClosed hC directed_id hX).ofContinuousMulEquiv e.symm

end HasProCPresentation

end ProCGroups.ProC
