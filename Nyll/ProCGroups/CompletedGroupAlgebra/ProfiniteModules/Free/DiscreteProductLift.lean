/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Free.ConvergentBasis
public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Free.ProductBasis

/-!
# Homomorphisms from products to discrete modules

For a discrete target, convergence to zero is precisely finite support.
The continuous extension from a product basis is the finite linear
combination with those support coordinates.
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace FreeModule

open Filter
open scoped Topology

variable {R S : Type*} [Ring R]
variable {N : Type*} [AddCommGroup N] [Module R N] [TopologicalSpace N]

/-- A discrete-valued function converges to zero if and only if it is
finitely supported. -/
theorem mapConvergesToZero_iff_finite_support [DiscreteTopology N] (f : S → N) :
    MapConvergesToZero f ↔ (Function.support f).Finite := by
  constructor
  · intro hf
    exact mem_cofinite.mp (hf ((isOpen_discrete ({0} : Set N)).mem_nhds rfl))
  · intro hf U hu
    apply mem_cofinite.mpr
    refine hf.subset fun s hs h ↦ hs ?_
    change f s ∈ U
    rw [h]
    exact mem_of_mem_nhds hu

variable (R) [TopologicalSpace R] [ContinuousSMul R N] [IsTopologicalAddGroup N]

/-- Sum over a specified finite set of coordinates. -/
def partialLift (f : S → N) (t : Finset S) : (S → R) →L[R] N where
  toFun v := ∑ i ∈ t, v i • f i
  map_add' := by
    intro v w
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' := by
    intro r v
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]
  cont := continuous_finsetSum _ fun i _ ↦ (continuous_apply i).smul continuous_const

/-- Summing over a finite set containing the support gives the required values
on all coordinate vectors. -/
theorem partialLift_basis {f : S → N} {t : Finset S}
    (ht : Function.support f ⊆ (t : Set S)) (s : S) :
    partialLift R f t (productBasis R S s) = f s := by
  change ∑ i ∈ t, productBasis R S s i • f i = f s
  rw [Finset.sum_eq_single s]
  · rw [productBasis_self, one_smul]
  · intro i _ hi
    rw [productBasis_other R S hi, zero_smul]
  · intro hs
    have h : f s = 0 := of_not_not fun h ↦ hs (ht h)
    rw [h, smul_zero]

/-- Maps to discrete modules have the unique extension property on a
product basis. -/
theorem hasConvergentLiftTo_product_discrete [DiscreteTopology N] :
    HasConvergentLiftTo R (productBasis R S) N := by
  intro f hf
  have ht := (mapConvergesToZero_iff_finite_support f).mp hf
  have he (s : S) : partialLift R f ht.toFinset (productBasis R S s) = f s :=
    partialLift_basis R (fun _ h ↦ ht.mem_toFinset.mpr h) s
  exact ⟨partialLift R f ht.toFinset, he,
    fun G hG ↦ ext_of_dense (dense_span_productBasis R S) fun s ↦ (hG s).trans (he s).symm⟩

end FreeModule

end CompletedGroupAlgebra
