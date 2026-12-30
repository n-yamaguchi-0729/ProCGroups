/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Algebra.GroupWithZero.Action.Basic
public import Mathlib.Algebra.Group.Subgroup.Basic

/-!
# Equivariant continuous homomorphisms

The continuous additive maps commuting with an action form an additive
subgroup of the group of continuous homomorphisms. We record the identity
and composition used for group modules (Ribes–Zalesskii, §5.3).
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace GroupModule

variable (G M N : Type*) [Group G] [AddCommGroup M] [AddCommGroup N] [TopologicalSpace M]
  [TopologicalSpace N] [IsTopologicalAddGroup N] [DistribMulAction G M] [DistribMulAction G N]

/-- The additive subgroup of equivariant continuous homomorphisms. -/
def homSubgroup : AddSubgroup (M →ₜ+ N) where
  carrier := {f | ∀ g : G, ∀ x : M, f (g • x) = g • f x}
  zero_mem' := fun g _ ↦ (smul_zero g).symm
  add_mem' := fun {f h} hf hh g x ↦ (congrArg₂ (· + ·) (hf g x) (hh g x)).trans
    (smul_add g (f x) (h x)).symm
  neg_mem' := fun {f} hf g x ↦ (congrArg Neg.neg (hf g x)).trans (smul_neg g (f x)).symm

/-- The group of morphisms of topological group modules. -/
abbrev Hom := ↥(homSubgroup G M N)

variable {G M N}

/-- Equivariance of a morphism. -/
theorem Hom.map_smul (f : Hom G M N) (g : G) (x : M) : f.val (g • x) = g • f.val x :=
  f.property g x

/-- Identity morphism. -/
def identity (G M : Type*) [Group G] [AddCommGroup M] [TopologicalSpace M]
    [IsTopologicalAddGroup M] [DistribMulAction G M] : Hom G M M :=
  ⟨ContinuousAddMonoidHom.id M, fun _ _ ↦ rfl⟩

/-- Composition of continuous equivariant additive homomorphisms. -/
def Hom.comp {P : Type*} [AddCommGroup P] [TopologicalSpace P] [IsTopologicalAddGroup P]
    [DistribMulAction G P] (g : Hom G N P) (f : Hom G M N) : Hom G M P :=
  ⟨g.val.comp f.val, fun a x ↦
    (congrArg g.val (f.map_smul a x)).trans (g.map_smul a (f.val x))⟩

/-- Equality of morphisms can be checked pointwise. -/
theorem Hom.ext {f g : Hom G M N} (h : ∀ x, f.val x = g.val x) : f = g :=
  Subtype.ext (DFunLike.ext _ _ h)

end GroupModule

end CompletedGroupAlgebra
