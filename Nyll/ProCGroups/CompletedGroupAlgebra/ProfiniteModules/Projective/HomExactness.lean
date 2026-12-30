/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Projective.ProfiniteExtension
public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Projective.HomShortExact

/-!
# Exactness across the profinite and discrete categories

In both categories Hom from a projective profinite module and Hom into
an injective discrete module take short exact sequences to short exact
sequences of abelian groups (Ribes–Zalesskii, §5.4 and Exercise 5.4.7).
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

open CompactOpenHom

universe w

variable {R A B C : Type*} [Ring R] [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  [Module R A] [Module R B] [Module R C] [TopologicalSpace A] [TopologicalSpace B]
  [TopologicalSpace C]
variable {M : Type*} [AddCommGroup M] [Module R M] [TopologicalSpace M]
variable [TopologicalSpace R] [CompactSpace R]
variable {i : C →L[R] B} {p : B →L[R] A}

section Covariant

variable [IsTopologicalAddGroup A] [IsTopologicalAddGroup B] [IsTopologicalAddGroup C]
variable [CompactSpace M] [ContinuousSMul R A] [ContinuousSMul R B]

/-- Projectivity makes Hom exact on short exact sequences of discrete modules. -/
theorem ProfiniteProjective.hom_discrete_exact [DiscreteTopology A] [DiscreteTopology B]
    (h : ProfiniteProjective.{w} R M) (hi : Function.Injective i)
    (he : Function.Exact i p) (hp : Function.Surjective p) : PostExact M i p :=
  postExact_of_lifting M (Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    i.continuous hi (fun _ _ ↦ isOpen_discrete _)).isEmbedding he hp h.discrete_lifting

/-- Projectivity makes Hom exact on short exact sequences of profinite modules. -/
theorem ProfiniteProjective.hom_profinite_exact [IsTopologicalAddGroup M]
    [ContinuousSMul R M] [TotallyDisconnectedSpace M] [CompactSpace A] [T2Space A]
    [TotallyDisconnectedSpace A] [CompactSpace B] [T2Space B] [TotallyDisconnectedSpace B]
    [CompactSpace C] (h : ProfiniteProjective.{w} R M) (hi : Function.Injective i)
    (he : Function.Exact i p) (hp : Function.Surjective p) : PostExact M i p :=
  postExact_of_lifting M (i.continuous.isClosedEmbedding hi).isEmbedding he hp h.lifting

end Covariant

variable [IsTopologicalAddGroup M] [ContinuousSMul R B] [IsTopologicalAddGroup B]

/-- Injectivity makes Hom exact on short exact sequences of discrete modules. -/
theorem DiscreteInjective.hom_discrete_exact [DiscreteTopology A] [DiscreteTopology B]
    (h : DiscreteInjective.{w} R M) (hi : Function.Injective i)
    (he : Function.Exact i p) (hp : Function.Surjective p) : PreExact M i p :=
  preExact_of_extension M hi he (IsOpenMap.isQuotientMap (fun _ _ ↦ isOpen_discrete _)
    p.continuous hp) h.extension

/-- Injectivity makes Hom exact on short exact sequences of profinite modules. -/
theorem DiscreteInjective.hom_profinite_exact [DiscreteTopology M] [ContinuousSMul R M]
    [CompactSpace C] [T2Space C] [IsTopologicalAddGroup C] [ContinuousSMul R C]
    [TotallyDisconnectedSpace C] [CompactSpace B] [T2Space B] [TotallyDisconnectedSpace B]
    [T2Space A] (h : DiscreteInjective.{w} R M) (hi : Function.Injective i)
    (he : Function.Exact i p) (hp : Function.Surjective p) : PreExact M i p :=
  preExact_of_extension M hi he (p.continuous.isClosedMap.isQuotientMap p.continuous hp)
    h.profinite_extension

end CompletedGroupAlgebra
