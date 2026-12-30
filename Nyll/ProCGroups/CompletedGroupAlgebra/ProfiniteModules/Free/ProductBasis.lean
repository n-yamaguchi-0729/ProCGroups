/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Basic.Generators

/-!
# Coordinate vectors in a product module

An arbitrary product of copies of the coefficient ring has a topologically
generating family of coordinate vectors converging to zero. The approximating
net consists of finite linear combinations.
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace FreeModule

open Filter
open scoped Topology

variable (R S : Type*) [Ring R]

/-- The generator at a given coordinate of an arbitrary power of the ring. -/
def productBasis (s : S) : S → R := by
  classical
  exact Pi.single s 1

/-- The distinguished coordinate equals one. -/
theorem productBasis_self (s : S) : productBasis R S s s = 1 := by
  classical
  exact Pi.single_eq_same s 1

/-- All other coordinates vanish. -/
theorem productBasis_other {s t : S} (h : t ≠ s) : productBasis R S s t = 0 := by
  classical
  exact Pi.single_eq_of_ne h 1

/-- The finite partial sum agrees with the original vector on its index set. -/
theorem partial_sum_apply (v : S → R) (t : Finset S) {s : S} (hs : s ∈ t) :
    (∑ i ∈ t, v i • productBasis R S i) s = v s := by
  rw [Finset.sum_apply, Finset.sum_eq_single s]
  · rw [Pi.smul_apply, productBasis_self, smul_eq_mul, mul_one]
  · intro i _ h
    rw [Pi.smul_apply, productBasis_other R S (Ne.symm h), smul_zero]
  · exact fun h ↦ False.elim (h hs)

variable [TopologicalSpace R]

/-- The coordinate vectors converge to zero in the product topology. -/
theorem productBasis_converges : MapConvergesToZero (productBasis R S) := by
  apply tendsto_pi_nhds.mpr
  intro s
  exact tendsto_const_nhds.congr' ((eventually_cofinite_ne s).mono
    fun _ h ↦ (productBasis_other R S (Ne.symm h)).symm)

/-- The finite partial sums of a vector converge to it. -/
theorem partial_sum_tendsto (v : S → R) :
    Tendsto (fun t : Finset S ↦ ∑ i ∈ t, v i • productBasis R S i) atTop (𝓝 v) := by
  apply tendsto_pi_nhds.mpr
  intro s
  exact tendsto_const_nhds.congr' ((eventually_ge_atTop ({s} : Finset S)).mono
    fun t h ↦ (partial_sum_apply R S v t (Finset.singleton_subset_iff.mp h)).symm)

/-- The coordinate vectors topologically generate the whole product. -/
theorem dense_span_productBasis :
    Dense (Submodule.span R (Set.range (productBasis R S)) : Set (S → R)) := by
  intro v
  refine mem_closure_of_tendsto (partial_sum_tendsto R S v) (Eventually.of_forall fun t ↦ ?_)
  exact Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))

end FreeModule

end CompletedGroupAlgebra
