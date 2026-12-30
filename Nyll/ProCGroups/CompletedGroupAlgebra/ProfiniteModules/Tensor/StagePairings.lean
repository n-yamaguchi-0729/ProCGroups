/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Tensor.StageFactor
public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Tensor.TransposePairing

/-!
# Descent and eventual vanishing of balanced pairings

Apply linear descent twice, transposing the pairing between the two
applications. Dually, a pairing trivial on the limit becomes trivial
after two transitions. The transition maps may be nonsurjective.
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace TensorLimit

open ProCGroups.InverseSystems CompactOpenHom

attribute [local instance] instAddCommGroupAddInverseLimit

variable {Λ : Type*} [Ring Λ] [TopologicalSpace Λ] [CompactSpace Λ]
variable {I : Type*} [Preorder I] (S : InverseSystem (I := I))
  [∀ i, AddCommGroup (S.X i)] [IsAddGroupSystem S]
  [∀ i, Module Λᵐᵒᵖ (S.X i)] [IsModuleSystem Λᵐᵒᵖ S]
  [∀ i, IsTopologicalAddGroup (S.X i)] [∀ i, CompactSpace (S.X i)]
  [∀ i, T2Space (S.X i)] [∀ i, TotallyDisconnectedSpace (S.X i)]
  [∀ i, ContinuousSMul Λᵐᵒᵖ (S.X i)]
variable {J : Type*} [Preorder J] (T : InverseSystem (I := J))
  [∀ i, AddCommGroup (T.X i)] [IsAddGroupSystem T]
  [∀ i, Module Λ (T.X i)] [IsModuleSystem Λ T]
  [∀ i, IsTopologicalAddGroup (T.X i)] [∀ i, CompactSpace (T.X i)]
  [∀ i, T2Space (T.X i)] [∀ i, TotallyDisconnectedSpace (T.X i)]
  [∀ i, ContinuousSMul Λ (T.X i)]

section

variable [IsDirectedOrder I] [Nonempty I] [IsDirectedOrder J] [Nonempty J]

/-- A balanced pairing on two inverse limits is pulled back from a
pair of stages (Ribes–Zalesskii, Lemma 5.5.2). -/
theorem factor_pairing (f : BalancedDual Λ S.inverseLimit T.inverseLimit) :
    ∃ i j, ∃ g : BalancedDual Λ (S.X i) (T.X j),
      ∀ a b, g.eval (S.projection i a) (T.projection j b) = f.eval a b := by
  obtain ⟨j, v, hv⟩ := factor_discrete T f.toMap
  let w := (BalancedDual.ofMap v).transpose
  obtain ⟨i, u, hu⟩ := factor_discrete S w
  refine ⟨i, j, BalancedDual.ofTranspose u, fun a b ↦ ?_⟩
  exact (congrArg (fun χ : ModuleDual (T.X j) ↦ χ.eval (T.projection j b)) (hu a)).trans
    (congrArg (fun χ : OppositeDual S.inverseLimit ↦ χ.eval a) (hv b))

end

variable [IsDirectedOrder I] [IsDirectedOrder J]

omit [CompactSpace Λ] [∀ i, TotallyDisconnectedSpace (S.X i)]
  [∀ i, TotallyDisconnectedSpace (T.X i)] [∀ i, IsTopologicalAddGroup (S.X i)]
  [∀ i, IsTopologicalAddGroup (T.X i)] in
/-- A stage pairing pulled back to the zero pairing on the limits
already vanishes on images of sufficiently late transitions. -/
theorem eventually_pairing_zero {i : I} {j : J} (f : BalancedDual Λ (S.X i) (T.X j))
    (hf : ∀ a b, f.eval (S.projection i a) (T.projection j b) = 1) :
    ∃ i' j', ∃ hi : i ≤ i', ∃ hj : j ≤ j',
      ∀ a b, f.eval (S.map hi a) (T.map hj b) = 1 := by
  let v := (OppositeDual.map (projectionLinear Λᵐᵒᵖ S i)).comp f.toMap
  have hv : Set.range (T.projection j) ⊆ v ⁻¹' {0} := by
    rintro _ ⟨b, rfl⟩
    exact OppositeDual.ext fun a ↦ hf a b
  obtain ⟨j', hj, hv'⟩ := eventually_range_subset T
    ((isOpen_discrete _).preimage v.continuous) hv
  let u := (ModuleDual.map (transitionLinear Λ T hj)).comp f.transpose
  have hu : Set.range (S.projection i) ⊆ u ⁻¹' {0} := by
    rintro _ ⟨a, rfl⟩
    apply ModuleDual.ext
    intro b
    have he : v (T.map hj b) = 0 := hv' ⟨b, rfl⟩
    exact congrArg (fun χ : OppositeDual S.inverseLimit ↦ χ.eval a) he
  obtain ⟨i', hi, hu'⟩ := eventually_range_subset S
    ((isOpen_discrete _).preimage u.continuous) hu
  refine ⟨i', j', hi, hj, fun a b ↦ ?_⟩
  have he : u (S.map hi a) = 0 := hu' ⟨a, rfl⟩
  exact congrArg (fun χ : ModuleDual (T.X j') ↦ χ.eval b) he

end TensorLimit

end CompletedGroupAlgebra
