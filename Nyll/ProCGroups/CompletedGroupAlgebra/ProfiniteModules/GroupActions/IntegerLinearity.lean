/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.GroupActions.IntegerUniqueness
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic

/-!
# Automatic linearity over the profinite integers

Continuous additive homomorphisms preserve profinite integer actions,
and continuous group actions by additive automorphisms commute with
the profinite scalars. Thus the canonical structures are functorial.
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

open ProCGroups.Completion

namespace IntegerAction

variable {M : Type*} [AddCommGroup M] [TopologicalSpace M]
variable [Module ProfiniteInteger M] [ContinuousSMul ProfiniteInteger M]

section Maps

variable {N : Type*} [AddCommGroup N] [TopologicalSpace N] [T2Space N]
  [Module ProfiniteInteger N] [ContinuousSMul ProfiniteInteger N]

/-- Any continuous additive map commutes with profinite integer scalars. -/
theorem map_smul (f : M →ₜ+ N) (a : ProfiniteInteger) (x : M) : f (a • x) = a • f x := by
  refine congrFun (denseRange_cast.equalizer
    (f.continuous.comp (continuous_id.smul (continuous_const (y := x))))
    (continuous_id.smul (continuous_const (y := f x))) ?_) a
  funext n
  change f ((n : ProfiniteInteger) • x) = (n : ProfiniteInteger) • f x
  rw [Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, map_zsmul]

/-- Regard a continuous additive map as a continuous linear map over
the profinite integers. -/
def toLinearMap (f : M →ₜ+ N) : M →L[ProfiniteInteger] N where
  toFun := f
  map_add' := map_add f
  map_smul' := map_smul f
  cont := f.continuous

/-- The comparison of continuous additive maps and continuous linear maps
over the profinite integers is an additive equivalence. -/
def linearEquiv [IsTopologicalAddGroup N] :
    (M →ₜ+ N) ≃+ (M →L[ProfiniteInteger] N) where
  toFun := toLinearMap
  invFun f := ⟨f.toLinearMap.toAddMonoidHom, f.continuous⟩
  left_inv _ := DFunLike.ext _ _ fun _ ↦ rfl
  right_inv _ := ContinuousLinearMap.ext fun _ ↦ rfl
  map_add' _ _ := ContinuousLinearMap.ext fun _ ↦ rfl

end Maps

variable [T2Space M]

/-- Continuous additive group actions commute with the profinite scalar
action. -/
theorem smulCommClass (G : Type*) [Group G] [DistribMulAction G M] [ContinuousConstSMul G M] :
    SMulCommClass G ProfiniteInteger M where
  smul_comm g a x :=
    map_smul ⟨DistribSMul.toAddMonoidHom M g, continuous_const_smul g⟩ a x

/-- Every closed additive subgroup is a profinite integer submodule. -/
def submoduleOfClosed (H : AddSubgroup M) (hc : IsClosed (H : Set M)) :
    Submodule ProfiniteInteger M where
  carrier := H
  add_mem' := H.add_mem
  zero_mem' := H.zero_mem
  smul_mem' a x hx := by
    have hi : Set.range (fun n : ℤ ↦ (n : ProfiniteInteger)) ⊆
        (fun r : ProfiniteInteger ↦ r • x) ⁻¹' (H : Set M) := by
      rintro _ ⟨n, rfl⟩
      change (n : ProfiniteInteger) • x ∈ H
      rw [Int.cast_smul_eq_zsmul]
      exact H.zsmul_mem hx n
    exact closure_minimal hi (hc.preimage (continuous_id.smul continuous_const))
      (denseRange_cast a)

end IntegerAction

end CompletedGroupAlgebra
