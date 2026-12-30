/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Tensor.Pure

/-!
# The characters of the completed tensor product

The discrete balanced pairings identify with all characters of the
completed product. Thus a character trivial on all pure tensors is
trivial, and every closed subgroup containing all pure tensors is full.
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace CompletedTensor

open ProCGroups.Duality

variable {Λ : Type*} [Ring Λ]
variable {A : Type*} [AddCommGroup A] [TopologicalSpace A] [Module Λᵐᵒᵖ A]
variable {B : Type*} [AddCommGroup B] [TopologicalSpace B] [Module Λ B]
variable [ContinuousConstSMul Λᵐᵒᵖ A]
variable [IsTopologicalAddGroup A] [CompactSpace A] [T2Space A] [TotallyDisconnectedSpace A]
variable [CompactSpace B] [T2Space B]

/-- Characters of the completed tensor product are exactly the continuous
balanced pairings, by discrete biduality. -/
def dualEquiv : BalancedDual Λ A B ≃ₜ+ ModuleDual (CompletedTensor Λ A B) := by
  let e := discreteBidualEquiv (A := Multiplicative (BalancedDual Λ A B)) BalancedDual.isAddTorsion
  let a : BalancedDual Λ A B ≃+ ModuleDual (CompletedTensor Λ A B) :=
    MulEquiv.toAdditiveRight (G := BalancedDual Λ A B)
      (H := PontryaginDual (PontryaginDual (Multiplicative (BalancedDual Λ A B)))) e.toMulEquiv
  exact ⟨a, e.continuous, e.symm.continuous⟩

/-- The character attached to a pairing is evaluation at that pairing. -/
theorem dualEquiv_apply (f : BalancedDual Λ A B) (t : CompletedTensor Λ A B) :
    (dualEquiv f).eval t = t.eval f := rfl

/-- The character attached to a pairing takes the defining values on
pure tensors. -/
theorem dualEquiv_tmul (f : BalancedDual Λ A B) (a : A) (b : B) :
    (dualEquiv f).eval (tmul Λ a b) = f.eval a b := rfl

/-- A character trivial on all pure tensors vanishes. -/
theorem character_eq_zero {χ : ModuleDual (CompletedTensor Λ A B)}
    (h : ∀ a b, χ.eval (tmul Λ a b) = 1) : χ = 0 := by
  obtain ⟨f, rfl⟩ := dualEquiv.surjective χ
  have hf : f = 0 := BalancedDual.ext fun a b ↦ h a b
  rw [hf, map_zero]

/-- A closed additive subgroup containing the pure tensors is the entire
completed tensor product. -/
theorem eq_top_of_tmul_mem {H : AddSubgroup (CompletedTensor Λ A B)}
    (hc : IsClosed (H : Set (CompletedTensor Λ A B))) (h : ∀ a b, tmul Λ a b ∈ H) : H = ⊤ := by
  let X := Multiplicative (CompletedTensor Λ A B)
  have : NonarchimedeanGroup X := nonarchimedean_of_profinite
  apply top_unique
  intro t _
  by_contra hn
  obtain ⟨χ, hk, hχ⟩ := exists_circle_character_not_one
    (G := X) (H := H.toSubgroup) (x := Multiplicative.ofAdd t) hc hn
  have he : (Additive.ofMul χ : ModuleDual (CompletedTensor Λ A B)) = 0 :=
    character_eq_zero fun a b ↦ hk (h a b)
  exact hχ (congrArg (fun ψ ↦ ModuleDual.eval ψ t) he)

end CompletedTensor

end CompletedGroupAlgebra
