/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.GroupActions.CoinductionAdjunction
public import Mathlib.Algebra.Category.Grp.Injective

/-!
# Coinduced injectives for discrete group modules

Extension into a coinduced module amounts to extension in abelian groups.
A divisible target solves this by Baer's criterion, with no torsion
hypothesis on the domain or the ambient discrete module.
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace GroupModule

universe w

/-- Injectivity in the category of discrete modules for a topological group. -/
def IsInjective (G Q : Type*) [Group G] [TopologicalSpace G] [AddCommGroup Q]
    [TopologicalSpace Q] [DiscreteTopology Q] [DistribMulAction G Q] : Prop :=
  ∀ (A B : Type w) [AddCommGroup A] [AddCommGroup B] [TopologicalSpace A] [TopologicalSpace B]
    [DiscreteTopology A] [DiscreteTopology B] [DistribMulAction G A] [DistribMulAction G B]
    [ContinuousSMul G A] [ContinuousSMul G B] (i : Hom G A B), Function.Injective i.val →
      ∀ f : Hom G A Q, ∃ g : Hom G B Q, g.comp i = f

namespace Coinduced

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup E] [TopologicalSpace E] [DiscreteTopology E] [IsDivisibleBy E ℤ]
variable {A B : Type*} [AddCommGroup A] [AddCommGroup B] [TopologicalSpace A]
  [TopologicalSpace B] [DiscreteTopology A] [DiscreteTopology B] [DistribMulAction G A]
  [DistribMulAction G B] [ContinuousSMul G A] [ContinuousSMul G B]

omit [ContinuousSMul G A] [DiscreteTopology A] in
/-- The concrete extension problem into a coinduced module can be solved
over arbitrary universes. -/
theorem extension (i : Hom G A B) (hi : Function.Injective i.val)
    (f : Hom G A (Coinduced G E)) : ∃ g : Hom G B (Coinduced G E), g.comp i = f := by
  let : IsDivisibleBy E ℕ := AddGroup.isDivisibleBy_int_iff_isDivisibleBy_nat.mp inferInstance
  obtain ⟨u, hu⟩ := (Module.Baer.of_isDivisibleBy E).extension_property_addMonoidHom
    i.val.toAddMonoidHom hi (evaluate.comp f.val).toAddMonoidHom
  let F : B →ₜ+ E := ⟨u, continuous_of_discreteTopology⟩
  refine ⟨lift F, Hom.ext fun x ↦ ext fun k ↦ ?_⟩
  change u (k • i.val x) = (f.val x).toMap k
  rw [← i.map_smul]
  exact (DFunLike.congr_fun hu (k • x)).trans (evaluate_smul f x k)

variable (G E) [CompactSpace G]

/-- For a compact group the coinduced module of a discrete divisible
abelian group is injective in all universes. -/
theorem isInjective : IsInjective.{w} G (Coinduced G E) := by
  intro A B _ _ _ _ _ _ _ _ _ _ i hi f
  exact extension i hi f

end Coinduced

end GroupModule

end CompletedGroupAlgebra
