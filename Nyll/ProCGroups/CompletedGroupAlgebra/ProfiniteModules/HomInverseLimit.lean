/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.HomInverseSystem

/-!
# Covariant Hom commutes with inverse limits

For every locally compact source, the map obtained by projecting to every
stage is a topological isomorphism. In particular this includes discrete
modules over a profinite ring (Ribes–Zalesskii, Lemma 5.1.4(c)).
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace CompactOpenHom

open ProCGroups.InverseSystems

attribute [local instance] instAddCommGroupAddInverseLimit

variable (R : Type*) [Ring R] {I : Type*} [Preorder I] (S : InverseSystem (I := I))
  [∀ i, AddCommGroup (S.X i)] [IsAddGroupSystem S] [∀ i, Module R (S.X i)]
  [IsModuleSystem R S] [∀ i, IsTopologicalAddGroup (S.X i)]

variable (B : Type*) [AddCommGroup B] [TopologicalSpace B] [Module R B]

/-- The value of a compatible family at each point defines an element of the
inverse limit. These elements assemble into a continuous linear map. -/
def assemble (f : (inverseSystem R S B).inverseLimit) : CompactOpenHom R B S.inverseLimit :=
  ofMap {
    toFun x := ⟨fun i ↦ f.val i x, fun i j h ↦ DFunLike.congr_fun (f.property i j h) x⟩
    map_add' x y := Subtype.ext (funext fun i ↦ map_add (f.val i) x y)
    map_smul' r x := Subtype.ext (funext fun i ↦ map_smul (f.val i) r x)
    cont := by
      apply Continuous.subtype_mk
      exact continuous_pi fun i ↦ (f.val i).continuous }

/-- Coordinates of an assembled homomorphism are the original maps. -/
theorem assemble_apply (f : (inverseSystem R S B).inverseLimit) (x : B) (i : I) :
    (assemble R S B f x).val i = f.val i x := rfl

/-- The family obtained by projecting an assembled homomorphism is unchanged. -/
theorem projectHom_assemble (f : (inverseSystem R S B).inverseLimit) :
    projectHom R S B (assemble R S B f) = f :=
  Subtype.ext (funext fun _ ↦ ext fun _ ↦ rfl)

/-- Reassembling the stage projections recovers a homomorphism. -/
theorem assemble_projectHom (f : CompactOpenHom R B S.inverseLimit) :
    assemble R S B (projectHom R S B f) = f :=
  ext fun _ ↦ Subtype.ext (funext fun _ ↦ rfl)

variable [LocallyCompactSpace B]

/-- Joint evaluation supplies continuity of the inverse assembly operation. -/
theorem continuous_assemble : Continuous (assemble R S B) := by
  apply continuous_of_uncurry
  apply Continuous.subtype_mk
  exact continuous_pi fun i ↦
    (continuous_eval (F := CompactOpenHom R B (S.X i))).comp
      ((((inverseSystem R S B).continuous_projection i).comp continuous_fst).prodMk continuous_snd)

/-- Covariant Hom commutes with inverse limits as a topological additive group.
Neither surjectivity of transition maps nor directedness of the system is needed. -/
def inverseLimitEquiv :
    CompactOpenHom R B S.inverseLimit ≃ₜ+ (inverseSystem R S B).inverseLimit where
  toFun := projectHom R S B
  invFun := assemble R S B
  left_inv := assemble_projectHom R S B
  right_inv := projectHom_assemble R S B
  map_add' := map_add (projectHom R S B)
  continuous_toFun := (projectHom R S B).continuous
  continuous_invFun := continuous_assemble R S B

/-- At a stage the isomorphism is postcomposition by the projection. -/
theorem inverseLimitEquiv_apply (f : CompactOpenHom R B S.inverseLimit) (i : I) (x : B) :
    (inverseLimitEquiv R S B f).val i x = S.projection i (f x) := rfl

end CompactOpenHom

end CompletedGroupAlgebra
