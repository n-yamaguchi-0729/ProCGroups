/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Tensor.PairingAction
public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.GroupActions.IntegerLinearity

/-!
# Torsion in the group of balanced pairings

The canonical action of the profinite integers on the first module
commutes with every continuous right action. Thus the discrete group
of balanced pairings is a discrete module over a compact ring and is
torsion. Its character group is consequently profinite.
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace BalancedDual

open ProCGroups.Completion ProCGroups.Duality

variable {Λ : Type*} [Ring Λ]
variable {A : Type*} [AddCommGroup A] [TopologicalSpace A] [Module Λᵐᵒᵖ A]
variable {B : Type*} [AddCommGroup B] [TopologicalSpace B] [Module Λ B]
variable [ContinuousConstSMul Λᵐᵒᵖ A]

/-- Continuous additive scalar actions commute with profinite integers. -/
theorem integer_smulCommClass [Module ProfiniteInteger A] [ContinuousSMul ProfiniteInteger A]
    [T2Space A] : SMulCommClass ProfiniteInteger Λᵐᵒᵖ A where
  smul_comm r s a :=
    (IntegerAction.map_smul ⟨DistribSMul.toAddMonoidHom A s, continuous_const_smul s⟩ r a).symm

variable [IsTopologicalAddGroup A] [CompactSpace A] [T2Space A] [TotallyDisconnectedSpace A]
variable [CompactSpace B] [T2Space B]

/-- The additive group underlying the space of pairings is torsion. -/
theorem isAddTorsion : IsAddTorsion (BalancedDual Λ A B) := by
  let _ := IntegerAction.profiniteModule (M := A)
  have := IntegerAction.continuous_profiniteModule (M := A)
  have := integer_smulCommClass (Λ := Λ) (A := A)
  exact discreteModule_isAddTorsion ProfiniteIntegerᵐᵒᵖ _

/-- The dual of the balanced pairings is totally disconnected. -/
theorem dual_totallyDisconnected :
    TotallyDisconnectedSpace (OppositeDual (BalancedDual Λ A B)) :=
  dualGroup_totallyDisconnected_of_discrete_torsion
    (Multiplicative (BalancedDual Λ A B)) isAddTorsion

end BalancedDual

end CompletedGroupAlgebra
