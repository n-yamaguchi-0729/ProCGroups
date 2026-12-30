/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.NormalSubgroups.SimpleProducts.Coordinates
public import Nyll.ProCGroups.LocalWeight.OpenNormalWeight

/-!
# Recovering the number of factors from the topology

For an infinite product of nontrivial finite discrete groups the local
weight equals the cardinal of the index set. The coordinate kernels
form both a separating family and an injectively indexed family of
clopen subsets.
-/

@[expose] public section

namespace ProCGroups.NormalSubgroups.SimpleProduct

open LocalWeight
open scoped Cardinal

universe u v

variable {ι : Type u} (S : ι → Type v) [∀ i, Group (S i)]

/-- An infinite family of nontrivial groups has infinite product. -/
theorem infinite_product [∀ i, Nontrivial (S i)] [Infinite ι] : Infinite (∀ i, S i) := by
  classical
  choose x hx using fun i ↦ exists_ne (1 : S i)
  apply Infinite.of_injective (fun i ↦ Pi.mulSingle i (x i))
  intro i j he
  by_contra h
  apply hx i
  exact (Pi.mulSingle_eq_same i (x i)).symm.trans
    ((congrFun he i).trans (Pi.mulSingle_eq_of_ne h (x j)))

variable [∀ i, TopologicalSpace (S i)] [∀ i, DiscreteTopology (S i)]

private theorem isClopen_fiber (i : ι) :
    IsClopen {x : ∀ i, S i | x i = 1} :=
  IsClopen.preimage (s := {(1 : S i)}) ⟨isClosed_discrete _, isOpen_discrete _⟩
    (continuous_apply i)

/-- Each coordinate gives a distinct clopen set in a product of
nontrivial discrete groups. -/
theorem mk_le_rho [∀ i, Nontrivial (S i)] : Cardinal.lift.{v} #ι ≤ rho (∀ i, S i) := by
  classical
  let U : ι → {s : Set (∀ i, S i) // IsClopen s} :=
    fun i ↦ ⟨_, isClopen_fiber S i⟩
  have hi : Function.Injective U := by
    intro i j he
    by_contra h
    obtain ⟨a, ha⟩ := exists_ne (1 : S i)
    have hj : Pi.mulSingle i a ∈ (U j).val := Pi.mulSingle_eq_of_ne (Ne.symm h) _
    rw [← he] at hj
    exact ha ((Pi.mulSingle_eq_same i a).symm.trans hj)
  have h := Cardinal.lift_mk_le'.mpr ⟨⟨U, hi⟩⟩
  rw [Cardinal.lift_umax.{u, v}, Cardinal.lift_id'.{u, v}] at h
  exact h

variable [∀ i, Finite (S i)]

/-- Weight bound from the coordinate kernels. -/
theorem localWeight_le_mk [Nonempty ι] :
    localWeight (∀ i, S i) ≤ Cardinal.lift.{v} #ι := by
  apply localWeightAt_le_of_separating_clopens continuous_id IsOpenMap.id (1 : ∀ i, S i)
    (fun i ↦ {x | x i = 1}) (isClopen_fiber S) (fun _ ↦ rfl) (fun _ h ↦ funext h)
  · rw [← Cardinal.lift_one.{u, v}, Cardinal.lift_le]
    exact Cardinal.one_le_iff_ne_zero.mpr (Cardinal.mk_ne_zero ι)
  · rw [Cardinal.lift_id'.{u, v}, Cardinal.lift_umax.{u, v}]

variable [∀ i, Nontrivial (S i)]

/-- The index cardinal of an infinite product is exactly its local weight. -/
theorem localWeight_eq_mk [Infinite ι] :
    localWeight (∀ i, S i) = Cardinal.lift.{v} #ι := by
  have := infinite_product S
  obtain ⟨h, h'⟩ := localWeight_eq_weight_and_weight_eq_rho_of_infinite_profiniteGroup
    (∀ i, S i)
  exact le_antisymm (localWeight_le_mk S) ((mk_le_rho S).trans (h.trans h').ge)

/-- The same cardinal counts clopen subsets of the product. -/
theorem rho_eq_mk [Infinite ι] :
    rho (∀ i, S i) = Cardinal.lift.{v} #ι := by
  have := infinite_product S
  obtain ⟨h, h'⟩ := localWeight_eq_weight_and_weight_eq_rho_of_infinite_profiniteGroup
    (∀ i, S i)
  exact (h.trans h').symm.trans (localWeight_eq_mk S)

end ProCGroups.NormalSubgroups.SimpleProduct
