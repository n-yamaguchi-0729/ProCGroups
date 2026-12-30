/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.HomComposition

/-!
# The Hom module of a bimodule

Precomposition by the right action induces a continuous left action on
the compact-open space of left-linear maps. For profinite source and
discrete target this is a discrete module (Ribes–Zalesskii,
Proposition 5.5.4(b)).
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace CompactOpenHom

variable {Λ Δ : Type*} [Ring Λ] [Ring Δ]
variable {A : Type*} [AddCommGroup A] [TopologicalSpace A]
variable [Module Δ A] [Module Λᵐᵒᵖ A] [SMulCommClass Δ Λᵐᵒᵖ A] [ContinuousConstSMul Λᵐᵒᵖ A]
variable {M : Type*} [AddCommGroup M] [TopologicalSpace M] [Module Δ M]
variable [IsTopologicalAddGroup M]

/-- Right multiplication by a fixed scalar is left-linear. -/
def mulRight (r : Λ) : A →L[Δ] A where
  toFun a := MulOpposite.op r • a
  map_add' _ _ := smul_add _ _ _
  map_smul' d a := (smul_comm d (MulOpposite.op r) a).symm
  cont := continuous_const_smul _

/-- Action of the opposite of the source's right scalars on the Hom
group. We keep it named to allow independent scalars on the target. -/
@[instance_reducible] def sourceModule : Module Λ (CompactOpenHom Δ A M) where
  smul r := precomp M (mulRight r)
  one_smul f := ext fun a ↦ congrArg f (one_smul Λᵐᵒᵖ a)
  mul_smul r s f := ext fun a ↦
    congrArg f (mul_smul (MulOpposite.op s) (MulOpposite.op r) a)
  smul_zero _ := ext fun _ ↦ rfl
  smul_add _ _ _ := ext fun _ ↦ rfl
  add_smul r s f := ext fun a ↦
    (congrArg f (add_smul (MulOpposite.op r) (MulOpposite.op s) a)).trans (map_add f _ _)
  zero_smul f := ext fun a ↦ (congrArg f (zero_smul Λᵐᵒᵖ a)).trans (map_zero f)

attribute [local instance] sourceModule

/-- Evaluation of the action on the Hom module. -/
theorem source_smul_apply (r : Λ) (f : CompactOpenHom Δ A M) (a : A) :
    (r • f) a = f (MulOpposite.op r • a) := rfl

/-- The source action is continuous for each scalar. -/
theorem source_continuousConstSMul : ContinuousConstSMul Λ (CompactOpenHom Δ A M) where
  continuous_const_smul r := (precomp M (mulRight r)).continuous

/-- Joint continuity for a continuous action on a locally compact source. -/
theorem source_continuousSMul [LocallyCompactSpace A] [TopologicalSpace Λ]
    [ContinuousSMul Λᵐᵒᵖ A] : ContinuousSMul Λ (CompactOpenHom Δ A M) where
  continuous_smul := continuous_of_uncurry (continuous_eval.comp
    (continuous_fst.snd.prodMk
      ((MulOpposite.continuous_op.comp continuous_fst.fst).smul continuous_snd)))

end CompactOpenHom

end CompletedGroupAlgebra
