/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Tensor.TensorComparison
public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Tensor.StagePairings
public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Tensor.NaturalDuality
public import Nyll.ProCGroups.InverseSystems.ProjectionImageSystems

/-!
# Surjectivity of the tensor comparison

A character trivial on the projected image of the tensor product
already vanishes after a transition. It therefore annihilates the
projection of every compatible family. Apply character separation
and compactness to lift the whole family (Ribes–Zalesskii,
Lemma 5.5.2).
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace TensorLimit

open ProCGroups.InverseSystems CompactOpenHom CompletedTensor

attribute [local instance] instAddCommGroupAddInverseLimit

open ProCGroups.Duality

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
variable [∀ i, ContinuousSMul Λ (T.X i)]
variable [IsDirectedOrder I] [IsDirectedOrder J]

/-- A character trivial on the image of a tensor projection pulls
back to the zero character at a later pair of stages. -/
theorem eventually_character_zero {i : I × J} (χ : ModuleDual ((system Λ S T).X i))
    (hχ : ∀ t, χ.eval (project Λ S T i t) = 1) :
    ∃ j, ∃ h : i ≤ j, ModuleDual.pullHom (transition Λ S T h) χ = 0 := by
  obtain ⟨f, rfl⟩ := dualEquiv.surjective χ
  have hf (a : S.inverseLimit) (b : T.inverseLimit) :
      f.eval (S.projection i.1 a) (T.projection i.2 b) = 1 := by
    have h := hχ (tmul Λ a b)
    rw [project_tmul, dualEquiv_tmul] at h
    exact h
  obtain ⟨j, k, hj, hk, he⟩ := eventually_pairing_zero S T f hf
  refine ⟨(j, k), ⟨hj, hk⟩, character_eq_zero fun a b ↦ ?_⟩
  rw [ModuleDual.pullHom_eval, transition_tmul, dualEquiv_tmul]
  exact he a b

/-- Every coordinate of a compatible family lies in the image of the
corresponding tensor projection. -/
theorem coordinate_mem_range (x : (system Λ S T).inverseLimit) (i : I × J) :
    x.val i ∈ Set.range (project Λ S T i) := by
  by_contra hn
  let P := (system Λ S T).X i
  let H := (project Λ S T i).toAddMonoidHom.range
  have hc : IsClosed (H : Set P) := (isCompact_range (project Λ S T i).continuous).isClosed
  have : NonarchimedeanGroup (Multiplicative P) := nonarchimedean_of_profinite
  obtain ⟨χ, hk, hχ⟩ := exists_circle_character_not_one
    (G := Multiplicative P) (H := H.toSubgroup) (x := Multiplicative.ofAdd (x.val i)) hc hn
  let ψ : ModuleDual P := Additive.ofMul χ
  obtain ⟨j, h, he⟩ := eventually_character_zero Λ S T (i := i) ψ (fun t ↦ hk ⟨t, rfl⟩)
  apply hχ
  change ψ.eval ((system Λ S T).projection i x) = 1
  rw [← (system Λ S T).projection_compatible x i j h]
  exact congrArg (fun ξ ↦ ModuleDual.eval ξ (x.val j)) he

variable [Nonempty I] [Nonempty J] in
/-- Compactness and coordinatewise membership give surjectivity. -/
theorem comparison_surjective : Function.Surjective (comparison Λ S T) := by
  intro x
  have hc := (isCompact_range (comparison Λ S T).continuous).isClosed
  apply (InverseSystem.mem_isClosed_iff_forall_projection_mem (S := system Λ S T)
    (by
      intro i j
      obtain ⟨k, hik, hjk⟩ := exists_ge_ge i.1 j.1
      obtain ⟨l, hil, hjl⟩ := exists_ge_ge i.2 j.2
      exact ⟨(k, l), ⟨hik, hil⟩, ⟨hjk, hjl⟩⟩) hc (x := x)).mpr
  intro i
  obtain ⟨t, ht⟩ := coordinate_mem_range Λ S T x i
  exact ⟨comparison Λ S T t, ⟨t, rfl⟩, ht⟩

end TensorLimit

end CompletedGroupAlgebra
