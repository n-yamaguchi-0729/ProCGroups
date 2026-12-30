/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.AbstractTensor.LeftAction
public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.AbstractTensor.FiniteGeneration
public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Tensor.MapAdditivity

/-!
# The map from the abstract tensor into the completed tensor

The algebraic tensor always maps densely into the completed tensor.
When a factor is finitely generated, a compactness argument gives
surjectivity (Ribes–Zalesskii, §5.5).
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace AbstractTensor

variable {Λ : Type*} [Ring Λ]
variable {A : Type*} [AddCommGroup A] [Module Λᵐᵒᵖ A]
variable {B : Type*} [AddCommGroup B] [Module Λ B]
variable [TopologicalSpace A] [TopologicalSpace B] [ContinuousConstSMul Λᵐᵒᵖ A]
variable [CompactSpace A] [T2Space A] [IsTopologicalAddGroup A] [TotallyDisconnectedSpace A]
variable [CompactSpace B] [T2Space B]

variable (Λ) in
/-- The map from the algebraic tensor product to the completed one. -/
def completionMap : AbstractTensor Λ A B →+ CompletedTensor Λ A B :=
  Balanced.lift (Λ := Λ) (f := CompletedTensor.tmul Λ)
    ⟨CompletedTensor.add_tmul Λ, CompletedTensor.tmul_add Λ, CompletedTensor.tmul_balance Λ⟩

variable (Λ) in
omit [T2Space A] [TotallyDisconnectedSpace A] in
/-- A pure tensor maps to the corresponding pure tensor. -/
theorem completionMap_tmul (a : A) (b : B) :
    completionMap Λ (tmul Λ a b) = CompletedTensor.tmul Λ a b := rfl

/-- Density of the algebraic tensor product in the completed one. -/
theorem completionMap_denseRange :
    DenseRange (completionMap (A := A) (B := B) Λ) :=
  CompletedTensor.dense_of_tmul_mem (H := (completionMap Λ).range)
    fun a b ↦ ⟨tmul Λ a b, rfl⟩

/-- Compactness gives surjectivity when the second factor is finitely
generated. Injectivity is a separate condition. -/
theorem completionMap_surjective [Module.Finite Λ B] :
    Function.Surjective (completionMap (A := A) (B := B) Λ) := by
  obtain ⟨n, v, hv⟩ := Module.Finite.exists_fin (R := Λ) (M := B)
  let g := (completionMap Λ).comp (sumRight Λ (A := A) v)
  have hg : Continuous g := by
    have he (x : Fin n → A) : g x = ∑ i, CompletedTensor.tmul Λ (x i) (v i) :=
      map_sum (completionMap Λ) (fun i ↦ tmul Λ (x i) (v i)) Finset.univ
    apply Continuous.congr _ (fun x ↦ (he x).symm)
    exact continuous_finsetSum _ fun i _ ↦
      (CompletedTensor.tmulRight Λ (v i)).continuous.comp (continuous_apply i)
  have hr : Set.range g = Set.range (completionMap (A := A) (B := B) Λ) :=
    (sumRight_surjective hv).range_comp _
  have hc := (isCompact_range hg).isClosed
  rw [hr] at hc
  intro t
  have ht := completionMap_denseRange (Λ := Λ) (A := A) (B := B) t
  rw [hc.closure_eq] at ht
  exact ht

variable {Δ : Type*} [Ring Δ] [Module Δ A] [SMulCommClass Δ Λᵐᵒᵖ A]
  [ContinuousConstSMul Δ A]

omit [T2Space A] [TotallyDisconnectedSpace A] in
/-- The completion map respects a commuting action. -/
theorem completionMap_smul (d : Δ) (t : AbstractTensor Λ A B) :
    completionMap Λ (d • t) = d • completionMap Λ t := by
  induction t using inductionOn with
  | pure a b =>
    rw [← smul_tmul, completionMap_tmul, completionMap_tmul, CompletedTensor.smul_tmul]
  | add s t hs ht => rw [smul_add, map_add, map_add, smul_add, hs, ht]

end AbstractTensor

end CompletedGroupAlgebra
