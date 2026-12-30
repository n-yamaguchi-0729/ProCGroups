/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.HomGluing

/-!
# Hom as an inverse limit over two variables

An arbitrary directed exhaustion of a discrete source module can be used
together with an inverse system in the target. The inverse to restriction
and projection is continuous since the domain is discrete.
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace CompactOpenHom

open ProCGroups.InverseSystems

attribute [local instance] instAddCommGroupAddInverseLimit

variable {R : Type*} [Ring R] {I : Type*} [Preorder I] (S : InverseSystem (I := I))
  [∀ i, AddCommGroup (S.X i)] [IsAddGroupSystem S] [∀ i, Module R (S.X i)]
  [IsModuleSystem R S] [∀ i, IsTopologicalAddGroup (S.X i)]

variable {J : Type*} [Preorder J] {B : Type*} [AddCommGroup B] [TopologicalSpace B] [Module R B]
  (C : J → Submodule R B) (hC : Monotone C)

variable (hd : Directed (· ≤ ·) (id : J → J)) (hcov : ∀ x : B, ∃ j, x ∈ C j) [DiscreteTopology B]

/-- Gluing followed by restriction and projection recovers the given family. -/
theorem restrictHom_glue (f : (restrictionSystem S C hC).inverseLimit) :
    restrictHom S C hC (glue S C hC hd hcov f) = f := by
  apply Subtype.ext
  funext p
  apply ext
  intro x
  exact congrArg (S.projection p.1) (gluedValue_eq S C hC hd hcov f x.property)

/-- Gluing the restrictions of a map gives that map. -/
theorem glue_restrictHom (f : CompactOpenHom R B S.inverseLimit) :
    glue S C hC hd hcov (restrictHom S C hC f) = f := by
  apply ext
  intro x
  obtain ⟨j, hx⟩ := hcov x
  exact (gluedValue_eq S C hC hd hcov (restrictHom S C hC f) hx).trans
    (Subtype.ext (funext fun _ ↦ rfl))

/-- Continuity of the assembly map on the product-indexed inverse limit. -/
theorem continuous_glue : Continuous (glue S C hC hd hcov) := by
  apply continuous_iff.mpr
  intro x
  change Continuous (fun f ↦ gluedValue S C hC hcov f x)
  obtain ⟨j, hx⟩ := hcov x
  have he : (fun f ↦ gluedValue S C hC hcov f x) =
      (fun f ↦ piece S C hC f j ⟨x, hx⟩) :=
    funext fun f ↦ gluedValue_eq S C hC hd hcov f hx
  rw [he]
  apply Continuous.subtype_mk
  exact continuous_pi fun i ↦
    (continuous_eval_const (F := CompactOpenHom R (C j) (S.X i)) (⟨x, hx⟩ : C j)).comp
      ((restrictionSystem S C hC).continuous_projection (i, j))

/-- The topological isomorphism of Ribes–Zalesskii, Lemma 5.1.4(b). The pieces
of the discrete source need only be a directed union of submodules. -/
def restrictionLimitEquiv :
    CompactOpenHom R B S.inverseLimit ≃ₜ+ (restrictionSystem S C hC).inverseLimit where
  toFun := restrictHom S C hC
  invFun := glue S C hC hd hcov
  left_inv := glue_restrictHom S C hC hd hcov
  right_inv := restrictHom_glue S C hC hd hcov
  map_add' := map_add (restrictHom S C hC)
  continuous_toFun := (restrictHom S C hC).continuous
  continuous_invFun := continuous_glue S C hC hd hcov

/-- Each component of the isomorphism is obtained by restriction to a
submodule and projection to a stage. -/
theorem restrictionLimitEquiv_apply (f : CompactOpenHom R B S.inverseLimit)
    (i : I) (j : J) (x : C j) :
    (restrictionLimitEquiv S C hC hd hcov f).val (i, j) x = S.projection i (f x.val) := rfl

end CompactOpenHom

end CompletedGroupAlgebra
