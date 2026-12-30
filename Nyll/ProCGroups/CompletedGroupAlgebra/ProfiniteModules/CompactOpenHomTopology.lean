/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.CompactOpenHom
public import Mathlib.Topology.Connected.TotallyDisconnected

/-!
# Compactness and discreteness for spaces of homomorphisms

Homomorphisms out of a discrete module inherit the topology of pointwise
convergence. Those into a profinite module form a closed subspace of a product
of profinite spaces. Conversely the homomorphisms from a compact module to a
discrete one form a discrete space (Ribes–Zalesskii, Lemma 5.1.4).
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace CompactOpenHom

variable {R M N : Type*} [Ring R] [AddCommGroup M] [AddCommGroup N] [Module R M]
  [Module R N] [TopologicalSpace M] [TopologicalSpace N]

/-- The image of the compact-open embedding is cut out by the linearity equations. -/
theorem range_toContinuousMap :
    Set.range (toContinuousMap : CompactOpenHom R M N → C(M, N)) =
      {f : C(M, N) | ∀ x y, f (x + y) = f x + f y} ∩
      {f : C(M, N) | ∀ r : R, ∀ x, f (r • x) = r • f x} := by
  ext f
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨map_add g, map_smul g⟩
  · rintro ⟨ha, hs⟩
    exact ⟨ofMap { toFun := f, map_add' := ha, map_smul' := hs, cont := f.continuous }, rfl⟩

/-- The compact-open embedding is closed for Hausdorff targets. -/
theorem isClosedEmbedding_toContinuousMap [T2Space N] [ContinuousAdd N]
    [ContinuousConstSMul R N] :
    Topology.IsClosedEmbedding (toContinuousMap : CompactOpenHom R M N → C(M, N)) := by
  refine ⟨isEmbedding_toContinuousMap, ?_⟩
  rw [range_toContinuousMap]
  simp only [Set.ofPred_forall]
  exact IsClosed.inter
    (isClosed_iInter fun x ↦ isClosed_iInter fun y ↦ isClosed_eq
      (continuous_eval_const (x + y)) ((continuous_eval_const x).add (continuous_eval_const y)))
    (isClosed_iInter fun r ↦ isClosed_iInter fun x ↦ isClosed_eq
      (continuous_eval_const (r • x)) ((continuous_eval_const x).const_smul r))

/-- A totally disconnected target gives a totally disconnected Hom space. -/
instance [TotallyDisconnectedSpace N] : TotallyDisconnectedSpace (CompactOpenHom R M N) := by
  apply (totallyDisconnectedSpace_iff _).mpr
  intro s _ hs f hf g hg
  apply ext
  intro x
  exact (hs.image _ (continuous_eval_const x).continuousOn).subsingleton
    ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩

/-- With a discrete source the compact-open topology is the topology of pointwise
convergence. -/
theorem isEmbedding_coe [DiscreteTopology M] :
    Topology.IsEmbedding (DFunLike.coe : CompactOpenHom R M N → (M → N)) :=
  ContinuousMap.homeoFnOfDiscrete.isEmbedding.comp isEmbedding_toContinuousMap

/-- For a discrete source, continuity into the Hom space can be tested at every
element of the source. -/
theorem continuous_iff [DiscreteTopology M] {X : Type*} [TopologicalSpace X]
    {f : X → CompactOpenHom R M N} :
    Continuous f ↔ ∀ x, Continuous (fun t ↦ f t x) := by
  rw [isEmbedding_coe.continuous_iff, continuous_pi_iff]
  rfl

/-- Homomorphisms from a discrete module into a compact Hausdorff module form
a compact space. -/
instance [DiscreteTopology M] [CompactSpace N] [T2Space N] [ContinuousAdd N]
    [ContinuousConstSMul R N] : CompactSpace (CompactOpenHom R M N) :=
  (ContinuousMap.homeoFnOfDiscrete.isClosedEmbedding.comp
    isClosedEmbedding_toContinuousMap).compactSpace

/-- Homomorphisms from a compact module into a discrete module have the
discrete compact-open topology. -/
instance [CompactSpace M] [DiscreteTopology N] [IsTopologicalAddGroup N] :
    DiscreteTopology (CompactOpenHom R M N) := by
  apply discreteTopology_iff_isOpen_singleton_zero.mpr
  have he : ({0} : Set (CompactOpenHom R M N)) =
      toContinuousMap ⁻¹' {f : C(M, N) | Set.MapsTo f Set.univ {0}} := by
    ext f
    constructor
    · rintro (rfl : f = 0)
      exact fun _ _ ↦ rfl
    · exact fun h ↦ ext fun x ↦ h (Set.mem_univ x)
  rw [he]
  exact (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ (isOpen_discrete _)).preimage
    isEmbedding_toContinuousMap.continuous

end CompactOpenHom

end CompletedGroupAlgebra
