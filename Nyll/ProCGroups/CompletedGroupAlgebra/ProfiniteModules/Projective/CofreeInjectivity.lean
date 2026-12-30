/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Projective.InjectiveDual
public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Projective.EnoughProjectives

/-!
# Cofree discrete modules and injectivity

A discrete module is cofree if its character module is a free profinite
module over the opposite ring. We establish injectivity, its descent to
factors, and a concrete family of cofree modules via character groups
of powers of the opposite ring (Ribes–Zalesskii, Proposition 5.4.4).
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

universe v w z t

/-- Cofreeness of a discrete topological module. -/
def DiscreteCofree (R Q : Type*) [Ring R] [TopologicalSpace R] [AddCommGroup Q]
    [Module R Q] [TopologicalSpace Q] [ContinuousConstSMul R Q] : Prop :=
  ProfiniteFree.{v, w} Rᵐᵒᵖ (ModuleDual Q)

variable {R M : Type*} [Ring R] [TopologicalSpace R]
  [AddCommGroup M] [Module R M] [TopologicalSpace M]

/-- The left character module of a free profinite right module is cofree. -/
theorem ProfiniteFree.oppositeDual_cofree {P : Type*} [AddCommGroup P] [Module Rᵐᵒᵖ P]
    [TopologicalSpace P] [CompactSpace P] [IsTopologicalAddGroup P]
    [TotallyDisconnectedSpace P] [ContinuousConstSMul Rᵐᵒᵖ P]
    (h : ProfiniteFree.{v, w} Rᵐᵒᵖ P) : DiscreteCofree.{v, w} R (OppositeDual P) :=
  h.congr (OppositeDual.rightProfiniteEquiv R P)

/-- A discrete cofree module over a compact ring is injective
(Ribes–Zalesskii, Proposition 5.4.4(a)). -/
theorem DiscreteCofree.injective [CompactSpace R] [DiscreteTopology M] [ContinuousSMul R M]
    (h : DiscreteCofree.{v, w} R M) : DiscreteInjective.{z} R M := by
  have := ModuleDual.totallyDisconnectedSpace R M
  apply (discreteInjective_iff_dual_projective.{z, z}).mpr
  exact ProfiniteFree.projective h

/-- Every factor of a cofree module is injective. -/
theorem DiscreteCofree.injective_of_factor
    {N : Type*} [AddCommGroup N] [Module R N] [TopologicalSpace N]
    [CompactSpace R] [DiscreteTopology N] [ContinuousSMul R N]
    (h : DiscreteCofree.{t, w} R N) (hf : IsModuleFactor R M N) :
    DiscreteInjective.{z} R M :=
  hf.injective h.injective

variable (R) [IsTopologicalRing R] [CompactSpace R] [TotallyDisconnectedSpace R]

/-- Characters of a power of the opposite ring form a cofree module. -/
theorem discreteCofree_dual_product (S : Type v) :
    DiscreteCofree.{v, w} R (OppositeDual (S → Rᵐᵒᵖ)) := by
  have : TotallyDisconnectedSpace Rᵐᵒᵖ := MulOpposite.opHomeomorph.totallyDisconnectedSpace
  exact (profiniteFree_product Rᵐᵒᵖ S).oppositeDual_cofree

/-- Characters of a power of the opposite ring form an injective module. -/
theorem discreteInjective_dual_product (S : Type v) :
    DiscreteInjective.{w} R (OppositeDual (S → Rᵐᵒᵖ)) :=
  (discreteCofree_dual_product.{v, w} R S).injective

end CompletedGroupAlgebra
