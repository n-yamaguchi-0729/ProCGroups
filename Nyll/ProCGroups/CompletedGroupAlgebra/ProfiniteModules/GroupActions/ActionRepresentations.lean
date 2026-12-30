/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Module.End
public import Mathlib.Algebra.Module.Hom
public import Mathlib.Algebra.GroupWithZero.Action.Basic
public import Mathlib.Topology.Algebra.MulAction

/-!
# Group and ring actions as representations

For an abelian group, an action by a group of automorphisms or a module
structure over a ring is equivalent data to the corresponding abstract
representation. On a finite discrete module continuity can be tested
pointwise (Ribes–Zalesskii, Exercise 5.3.4).
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace GroupModule

variable (G R M : Type*) [Group G] [Ring R] [AddCommGroup M]

variable {G M} in
/-- The action corresponding to a homomorphism into the group of additive
automorphisms. -/
@[instance_reducible]
def actionOfHom (φ : G →* Multiplicative (AddAut M)) : DistribMulAction G M where
  smul g x := (φ g).toAdd x
  one_smul x :=
    congrArg (fun a : Multiplicative (AddAut M) ↦ a.toAdd x) (map_one φ)
  mul_smul g k x :=
    congrArg (fun a : Multiplicative (AddAut M) ↦ a.toAdd x) (map_mul φ g k)
  smul_zero g := map_zero (φ g).toAdd
  smul_add g x y := map_add (φ g).toAdd x y

/-- Additive actions are homomorphisms into the automorphism group. -/
def actionHomEquiv : DistribMulAction G M ≃ (G →* Multiplicative (AddAut M)) where
  toFun a := letI := a; DistribMulAction.toAddAut G M
  invFun := actionOfHom
  left_inv _ := DistribMulAction.ext rfl
  right_inv _ := MonoidHom.ext fun _ ↦ AddEquiv.ext fun _ ↦ rfl

/-- Module structures are ring homomorphisms into the endomorphism ring. -/
def moduleHomEquiv : Module R M ≃ (R →+* AddMonoid.End M) where
  toFun a := letI := a; Module.toAddMonoidEnd R M
  invFun := Module.compHom M
  left_inv _ := Module.ext rfl
  right_inv _ := RingHom.ext fun _ ↦ AddMonoidHom.ext fun _ ↦ rfl

variable {G R M}

omit [AddCommGroup M] in
/-- For a finite discrete module, continuity of the homomorphism into a
discrete transformation group or ring is pointwise continuity. -/
theorem continuous_iff_pointwise {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [DiscreteTopology Y] [TopologicalSpace M] [DiscreteTopology M] [Finite M]
    (f : X → Y) (e : Y → M → M) (he : Function.Injective e) :
    Continuous f ↔ ∀ x : M, Continuous fun a ↦ e (f a) x := by
  have h : Topology.IsEmbedding e :=
    (Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap continuous_of_discreteTopology he
      (fun _ _ ↦ isOpen_discrete _)).isEmbedding
  exact h.continuous_iff.trans continuous_pi_iff

end GroupModule

end CompletedGroupAlgebra
