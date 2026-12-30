/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.GroupActions.CoinducedFunctor
public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.GroupActions.OpenStabilizers

/-!
# The orbit embedding into coinduced functions

The natural map from a module to the continuous functions on the group
with values in its underlying abelian group has an additive retraction
by evaluation at the identity.
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace GroupModule

namespace Coinduced

variable {G M : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] [ContinuousSMul G M]

variable (G M) in
/-- The natural equivariant map given by orbit functions. -/
def orbitEmbedding : Hom G M (Coinduced G M) :=
  lift (ContinuousAddMonoidHom.id M)

/-- The image of a vector is its orbit map. -/
theorem orbitEmbedding_apply (x : M) (g : G) :
    ((orbitEmbedding G M).val x).toMap g = g • x :=
  rfl

variable (G M) in
/-- Evaluation splits the orbit map in the underlying abelian category. -/
theorem evaluate_orbitEmbedding :
    Function.LeftInverse evaluate (orbitEmbedding G M).val :=
  evaluate_lift (G := G) (ContinuousAddMonoidHom.id M)

variable (G M) in
/-- The orbit map is injective. -/
theorem orbitEmbedding_injective : Function.Injective (orbitEmbedding G M).val :=
  (evaluate_orbitEmbedding G M).injective

/-- Naturality of the orbit embedding. -/
theorem orbitEmbedding_natural {N : Type*} [AddCommGroup N] [TopologicalSpace N]
    [IsTopologicalAddGroup N] [DistribMulAction G N] [ContinuousSMul G N] (f : Hom G M N) :
    (map G f.val).comp (orbitEmbedding G M) = (orbitEmbedding G N).comp f :=
  Hom.ext fun x ↦ ext fun g ↦ f.map_smul g x

/-- The subgroup of invariant vectors consists exactly of those with
constant orbit functions. -/
theorem mem_fixed_iff_orbit_const (x : M) :
    x ∈ fixed M (⊤ : Subgroup G) ↔ (orbitEmbedding G M).val x = ofMap (ContinuousMap.const G x) :=
  ⟨fun h ↦ ext fun g ↦ h g (Subgroup.mem_top _), fun h g _ ↦
    congrArg (fun a ↦ a.toMap g) h⟩

end Coinduced

end GroupModule

end CompletedGroupAlgebra
