/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.GroupActions.CoinducedInjective
public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.GroupActions.CharacterEmbedding

/-!
# Enough injectives for discrete group modules

Embed an arbitrary discrete group module, including one with elements
of infinite order, in the coinduced module of its discrete divisible
power. This proves Ribes–Zalesskii, Proposition 5.4.5.
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace GroupModule

universe u v w

variable (G : Type u) (M : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M] [DistribMulAction G M]
  [ContinuousSMul G M]

/-- The concrete injection constructed from the orbit maps and all
rational characters of the underlying group. -/
def injectiveEmbedding : Hom G M (Coinduced G (DivisiblePower M)) :=
  Coinduced.lift (characterEvaluation M)

/-- Evaluation at the identity recovers all the additive characters. -/
theorem evaluate_injectiveEmbedding (x : M) :
    Coinduced.evaluate ((injectiveEmbedding G M).val x) = characterEvaluation M x :=
  Coinduced.evaluate_lift (G := G) (characterEvaluation M) x

/-- The coinduced embedding is a monomorphism. -/
theorem injectiveEmbedding_injective : Function.Injective (injectiveEmbedding G M).val :=
  Coinduced.lift_injective (characterEvaluation_injective M)

variable [CompactSpace G]

omit [TopologicalSpace M] [DiscreteTopology M] [DistribMulAction G M] [ContinuousSMul G M] in
/-- The explicit target of the embedding is injective. -/
theorem injectiveEmbedding_target : IsInjective.{w} G (Coinduced G (DivisiblePower M)) :=
  Coinduced.isInjective G (DivisiblePower M)

/-- The category of discrete modules for a compact topological group
has enough injectives. -/
theorem enoughInjectives :
    ∃ Q : Type (max u v), ∃ _ : AddCommGroup Q, ∃ _ : TopologicalSpace Q,
      ∃ _ : DiscreteTopology Q, ∃ _ : DistribMulAction G Q, ∃ _ : ContinuousSMul G Q,
        IsInjective.{w} G Q ∧ ∃ i : Hom G M Q, Function.Injective i.val :=
  ⟨Coinduced G (DivisiblePower M), inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, injectiveEmbedding_target G M, injectiveEmbedding G M,
    injectiveEmbedding_injective G M⟩

end GroupModule

end CompletedGroupAlgebra
