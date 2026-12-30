/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Tensor.PairingTorsion

/-!
# The completed tensor product

Realize the completed tensor product as the continuous character group
of the discrete group of balanced pairings. A commuting left module
structure on the first factor induces a continuous left action on the
tensor product (Ribes–Zalesskii, §5.5).
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

/-- The completed tensor product of a right module and a left module,
constructed as a compact character group for profinite factors. -/
def CompletedTensor (Λ A B : Type*) [Ring Λ] [AddCommGroup A] [AddCommGroup B]
    [TopologicalSpace A] [TopologicalSpace B] [Module Λᵐᵒᵖ A] [Module Λ B]
    [ContinuousConstSMul Λᵐᵒᵖ A] := OppositeDual (BalancedDual Λ A B)
  deriving AddCommGroup, TopologicalSpace

namespace CompletedTensor

variable {Λ : Type*} [Ring Λ]
variable {A : Type*} [AddCommGroup A] [TopologicalSpace A] [Module Λᵐᵒᵖ A]
variable {B : Type*} [AddCommGroup B] [TopologicalSpace B] [Module Λ B]
variable [ContinuousConstSMul Λᵐᵒᵖ A]

/-- A tensor as a character on balanced pairings. -/
def toDual (t : CompletedTensor Λ A B) : ModuleDual (BalancedDual Λ A B) := t

/-- Evaluation on a balanced pairing. -/
def eval (t : CompletedTensor Λ A B) (f : BalancedDual Λ A B) : Circle := t.toDual.eval f

/-- The balanced pairings detect all elements of the tensor product. -/
@[ext] theorem ext {s t : CompletedTensor Λ A B}
    (h : ∀ f, s.eval f = t.eval f) : s = t :=
  ModuleDual.ext h

/-- Evaluation takes sums to products. -/
theorem add_eval (s t : CompletedTensor Λ A B) (f : BalancedDual Λ A B) :
    (s + t).eval f = s.eval f * t.eval f := rfl

instance : IsTopologicalAddGroup (CompletedTensor Λ A B) :=
  inferInstanceAs (IsTopologicalAddGroup (OppositeDual (BalancedDual Λ A B)))

instance : T2Space (CompletedTensor Λ A B) :=
  inferInstanceAs (T2Space (OppositeDual (BalancedDual Λ A B)))

instance [CompactSpace A] [CompactSpace B] : CompactSpace (CompletedTensor Λ A B) :=
  inferInstanceAs (CompactSpace (OppositeDual (BalancedDual Λ A B)))

instance [CompactSpace A] [T2Space A] [IsTopologicalAddGroup A] [TotallyDisconnectedSpace A]
    [CompactSpace B] [T2Space B] : TotallyDisconnectedSpace (CompletedTensor Λ A B) :=
  BalancedDual.dual_totallyDisconnected

variable {Δ : Type*} [Ring Δ] [Module Δ A] [SMulCommClass Δ Λᵐᵒᵖ A]
  [ContinuousConstSMul Δ A]
variable [LocallyCompactSpace A] [LocallyCompactSpace B]

instance : Module Δ (CompletedTensor Λ A B) :=
  inferInstanceAs (Module Δ (OppositeDual (BalancedDual Λ A B)))

instance : ContinuousConstSMul Δ (CompletedTensor Λ A B) :=
  inferInstanceAs (ContinuousConstSMul Δ (OppositeDual (BalancedDual Λ A B)))

instance [TopologicalSpace Δ] [ContinuousSMul Δ A] [CompactSpace A] [CompactSpace B] :
    ContinuousSMul Δ (CompletedTensor Λ A B) :=
  inferInstanceAs (ContinuousSMul Δ (OppositeDual (BalancedDual Λ A B)))

/-- The scalar action on a tensor is dual to the action on pairings. -/
theorem smul_eval (d : Δ) (t : CompletedTensor Λ A B) (f : BalancedDual Λ A B) :
    (d • t).eval f = t.eval (MulOpposite.op d • f) := rfl

end CompletedTensor

end CompletedGroupAlgebra
