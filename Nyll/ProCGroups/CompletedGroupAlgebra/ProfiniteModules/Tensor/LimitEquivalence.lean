/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Tensor.ComparisonInjective
public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Tensor.ComparisonSurjective

/-!
# Completed tensor products commute with inverse limits

The canonical map is a topological additive isomorphism for any two
nonempty directed inverse systems of profinite modules over a compact
coefficient ring (Ribes–Zalesskii, Lemma 5.5.2).
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace TensorLimit

open ProCGroups.InverseSystems CompactOpenHom CompletedTensor

attribute [local instance] instAddCommGroupAddInverseLimit

variable (Λ : Type*) [Ring Λ] [TopologicalSpace Λ]
variable {I : Type*} [Preorder I] (S : InverseSystem (I := I))
  [∀ i, AddCommGroup (S.X i)] [IsAddGroupSystem S]
  [∀ i, Module Λᵐᵒᵖ (S.X i)] [IsModuleSystem Λᵐᵒᵖ S]
  [∀ i, IsTopologicalAddGroup (S.X i)] [∀ i, CompactSpace (S.X i)]
  [∀ i, T2Space (S.X i)] [∀ i, TotallyDisconnectedSpace (S.X i)]
  [∀ i, ContinuousSMul Λᵐᵒᵖ (S.X i)]
variable {J : Type*} [Preorder J] (T : InverseSystem (I := J))
  [∀ i, AddCommGroup (T.X i)] [IsAddGroupSystem T]
  [∀ i, Module Λ (T.X i)] [IsModuleSystem Λ T]
  [∀ i, CompactSpace (T.X i)] [∀ i, T2Space (T.X i)]
variable [CompactSpace Λ] [∀ i, IsTopologicalAddGroup (T.X i)]
  [∀ i, TotallyDisconnectedSpace (T.X i)] [∀ i, ContinuousSMul Λ (T.X i)]
variable [IsDirectedOrder I] [Nonempty I] [IsDirectedOrder J] [Nonempty J]

/-- The limit comparison as an isomorphism of topological abelian
groups. No surjectivity of the systems is required. -/
def equiv :
    CompletedTensor Λ S.inverseLimit T.inverseLimit ≃ₜ+ (system Λ S T).inverseLimit := by
  let e := AddEquiv.ofBijective (comparison Λ S T).toAddMonoidHom
    ⟨comparison_injective Λ S T, comparison_surjective Λ S T⟩
  have he : Continuous e.toEquiv := (comparison Λ S T).continuous
  exact ⟨e, he, he.homeoOfEquivCompactToT2.continuous_invFun⟩

/-- The forward map is the canonical comparison. -/
theorem equiv_apply (t : CompletedTensor Λ S.inverseLimit T.inverseLimit) :
    equiv Λ S T t = comparison Λ S T t := rfl

/-- The pure tensor of two families goes to the family of their
pairwise pure tensors. -/
theorem equiv_tmul (a : S.inverseLimit) (b : T.inverseLimit) (i : I × J) :
    (equiv Λ S T (tmul Λ a b)).val i =
      tmul Λ (S.projection i.1 a) (T.projection i.2 b) :=
  comparison_tmul Λ S T a b i

/-- The inverse map realizes a prescribed compatible tensor family. -/
theorem project_equiv_symm (x : (system Λ S T).inverseLimit) (i : I × J) :
    project Λ S T i ((equiv Λ S T).symm x) = x.val i :=
  congrArg (fun y ↦ y.val i) ((equiv Λ S T).apply_symm_apply x)

end TensorLimit

end CompletedGroupAlgebra
