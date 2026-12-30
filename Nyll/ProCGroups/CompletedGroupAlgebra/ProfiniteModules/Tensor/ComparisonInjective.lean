/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Tensor.TensorComparison
public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Tensor.StagePairings
public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Tensor.NaturalDuality

/-!
# Injectivity of the tensor comparison

Each character comes from a balanced pairing at a pair of stages.
Thus the two systems of coordinates distinguish all tensors, even for
nonsurjective transition maps (Ribes–Zalesskii, Lemma 5.5.2).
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

/-- Each character on the tensor of limits factors through the tensor
of two projections. -/
theorem factor_tensor_character (χ : ModuleDual (CompletedTensor Λ S.inverseLimit T.inverseLimit)) :
    ∃ i : I × J, ∃ ψ : ModuleDual ((system Λ S T).X i),
      ∀ t, ψ.eval (project Λ S T i t) = χ.eval t := by
  obtain ⟨f, rfl⟩ := dualEquiv.surjective χ
  obtain ⟨i, j, g, hg⟩ := factor_pairing S T f
  have he : ModuleDual.pullHom (project Λ S T (i, j)) (dualEquiv g) = dualEquiv f := by
    apply character_ext
    intro a b
    rw [ModuleDual.pullHom_eval, project_tmul, dualEquiv_tmul, dualEquiv_tmul]
    exact hg a b
  exact ⟨(i, j), dualEquiv g, fun t ↦ congrArg (fun ξ ↦ ModuleDual.eval ξ t) he⟩

/-- Equality in the tensor product can be tested at all pairs of stages. -/
theorem eq_of_forall_project {s t : CompletedTensor Λ S.inverseLimit T.inverseLimit}
    (h : ∀ i, project Λ S T i s = project Λ S T i t) : s = t := by
  apply CompletedTensor.ext
  intro f
  obtain ⟨i, ψ, hψ⟩ := factor_tensor_character Λ S T (dualEquiv f)
  exact (hψ s).symm.trans ((congrArg ψ.eval (h i)).trans (hψ t))

/-- The comparison map is injective. -/
theorem comparison_injective : Function.Injective (comparison Λ S T) :=
  fun _ _ h ↦ eq_of_forall_project Λ S T fun i ↦ congrArg (fun x ↦ x.val i) h

end TensorLimit

end CompletedGroupAlgebra
