/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.NormalSubgroups.SimpleProducts.FactorWeight

/-!
# Invariance of an infinite factor count

For infinite products the clopen algebra determines the number of
nontrivial finite factors. The spaces may belong to different universes.
-/

@[expose] public section

namespace ProCGroups.NormalSubgroups.SimpleProduct

open LocalWeight
open scoped Cardinal

universe u v w z

/-- Homeomorphic spaces have the same number of clopen sets. -/
theorem lift_rho_homeomorph {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) : Cardinal.lift.{v} (rho X) = Cardinal.lift.{u} (rho Y) := by
  let h : {U : Set X // IsClopen U} ≃ {V : Set Y // IsClopen V} :=
    { toFun := fun U ↦ ⟨_, U.property.preimage e.symm.continuous⟩
      invFun := fun V ↦ ⟨_, V.property.preimage e.continuous⟩
      left_inv := fun U ↦ Subtype.ext (Set.ext fun x ↦ by
        change e.symm (e x) ∈ U.val ↔ x ∈ U.val
        rw [e.symm_apply_apply])
      right_inv := fun V ↦ Subtype.ext (Set.ext fun y ↦ by
        change e (e.symm y) ∈ V.val ↔ y ∈ V.val
        rw [e.apply_symm_apply]) }
  exact Cardinal.lift_mk_eq'.mpr ⟨h⟩

variable {ι : Type u} {κ : Type v} {S : ι → Type w} {T : κ → Type z}
  [∀ i, Group (S i)] [∀ j, Group (T j)]
  [∀ i, Finite (S i)] [∀ j, Finite (T j)]
  [∀ i, Nontrivial (S i)] [∀ j, Nontrivial (T j)]
  [∀ i, TopologicalSpace (S i)] [∀ j, TopologicalSpace (T j)]
  [∀ i, DiscreteTopology (S i)] [∀ j, DiscreteTopology (T j)]

/-- A homeomorphism of infinite products of nontrivial finite groups gives
a bijection of the index sets. No group structure on the map is required. -/
theorem infinite_index_equiv [Infinite ι] [Infinite κ]
    (e : (∀ i, S i) ≃ₜ ∀ j, T j) : Nonempty (ι ≃ κ) := by
  have h := lift_rho_homeomorph e
  rw [rho_eq_mk S, rho_eq_mk T, Cardinal.lift_lift, Cardinal.lift_lift] at h
  exact Cardinal.lift_mk_eq.{u, v, max w z}.mp h

end ProCGroups.NormalSubgroups.SimpleProduct
