/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.Index

import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Logic.Equiv.Prod
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.Group

/-! # Cardinalities of intersecting orbits

When two subgroups multiply onto the ambient group, every translate of one orbit
meets the other in the same number of points. Counting the possible translates for
each pair of points then gives the intersection formula.
-/

@[expose] public section

namespace MulAction

private theorem orbitStabilizer_symm_fst {G X : Type*} [Group G] [MulAction G X] (x : X) (g : G) :
    (((orbitProdStabilizerEquivGroup G x).symm g).1 : X) = g • x :=
  rfl

/-- The cardinality of the elements taking a point into a subset of its orbit. -/
theorem natCard_smul_mem_of_subset_orbit {G X : Type*} [Group G] [MulAction G X]
    (x : X) (T : Set X) (hT : T ⊆ orbit G x) :
    Nat.card {g : G // g • x ∈ T} = Nat.card T * Nat.card (stabilizer G x) := by
  let restrictOrbit : {y : orbit G x // (y : X) ∈ T} ≃ T := {
    toFun y := ⟨y.val, y.property⟩
    invFun y := ⟨⟨y, hT y.property⟩, y.property⟩
    left_inv _ := rfl
    right_inv _ := rfl
  }
  let e : {g : G // g • x ∈ T} ≃ {p : orbit G x × stabilizer G x // (p.1 : X) ∈ T} :=
    (orbitProdStabilizerEquivGroup G x).symm.subtypeEquiv fun g ↦ by
      rw [orbitStabilizer_symm_fst x g]
  rw [← Nat.card_prod]
  exact Nat.card_congr (e.trans
    (Equiv.prodSubtypeFstEquivSubtypeProd.trans (Equiv.prodCongr restrictOrbit (Equiv.refl _))))

end MulAction

/-- A nonempty fiber of `(x, y) ↦ y⁻¹ * x` on two subgroups has the cardinality of
their intersection. -/
theorem Subgroup.natCard_fiber_inv_mul_eq_card_inf {G : Type*} [Group G]
    (H₁ H₂ : Subgroup G) {g : G} (a₁ : H₁) (a₂ : H₂) (hbase : (a₂ : G)⁻¹ * a₁ = g) :
    Nat.card {p : H₁ × H₂ // (p.2 : G)⁻¹ * p.1 = g} = Nat.card (H₁ ⊓ H₂ : Subgroup G) := by
  let translate := Equiv.prodCongr (Equiv.mulRight a₁) (Equiv.mulRight a₂)
  let shift : {p : H₁ × H₂ // (p.2 : G)⁻¹ * p.1 = 1} ≃
      {p : H₁ × H₂ // (p.2 : G)⁻¹ * p.1 = g} := translate.subtypeEquiv fun p ↦ by
    change (p.2 : G)⁻¹ * p.1 = 1 ↔ (((p.2 : G) * a₂)⁻¹ * ((p.1 : G) * a₁) = g)
    rw [show ((p.2 : G) * a₂)⁻¹ * ((p.1 : G) * a₁) =
      ((a₂ : G)⁻¹ * ((p.2 : G)⁻¹ * p.1)) * a₁ by group, ← hbase]
    constructor
    · intro hp
      rw [hp, mul_one]
    · intro hp
      exact mul_left_cancel ((mul_right_cancel hp).trans (mul_one ((a₂ : G)⁻¹)).symm)
  let diagonal : {p : H₁ × H₂ // (p.2 : G)⁻¹ * p.1 = 1} ≃ (H₁ ⊓ H₂ : Subgroup G) := {
    toFun p := ⟨p.val.1, Subgroup.mem_inf.mpr
      ⟨p.val.1.property, (inv_mul_eq_one.mp p.property) ▸ p.val.2.property⟩⟩
    invFun x := ⟨(⟨x, (Subgroup.mem_inf.mp x.property).1⟩,
      ⟨x, (Subgroup.mem_inf.mp x.property).2⟩), inv_mul_cancel (x : G)⟩
    left_inv p := Subtype.ext (Prod.ext rfl (Subtype.ext (inv_mul_eq_one.mp p.property).symm))
    right_inv _ := rfl
  }
  exact Nat.card_congr (shift.symm.trans diagonal)

namespace AlgebraicCurves.Foundations.Algebra.Proofs.MulAction_ncard_orbit_inter_orbit_mul_card

open MulAction

namespace S11Orbit

private theorem card_sigma_eq_mul {β : Type*} {F : β → Type*}
    (hfinite : ∀ b, Finite (F b)) (c : ℕ) (hc : ∀ b, Nat.card (F b) = c) :
    Nat.card (Σ b, F b) = Nat.card β * c := by
  let enumerate (b : β) : F b ≃ Fin c := by
    have : Finite (F b) := hfinite b
    exact Finite.equivFinOfCardEq (hc b)
  let e := (Equiv.sigmaCongrRight enumerate).trans (Equiv.sigmaEquivProd β (Fin c))
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_fin]

theorem card_eq_mul_of_card_fiber {α β : Type*} [Finite α] [Finite β] (f : α → β) (c : ℕ)
    (hc : ∀ b, Nat.card {a // f a = b} = c) : Nat.card α = Nat.card β * c := by
  rw [Nat.card_congr (Equiv.sigmaFiberEquiv f).symm]
  exact card_sigma_eq_mul (fun _ ↦ inferInstance) c hc

theorem card_preimage_eq_mul_of_card_fiber {α β : Type*} [Finite α] [Finite β] (f : α → β) (c : ℕ)
    (hc : ∀ b, Nat.card {a // f a = b} = c) (t : Set β) :
    Nat.card {a // f a ∈ t} = Nat.card t * c := by
  let e := Equiv.sigmaSubtypeFiberEquivSubtype f
    (p := fun a ↦ f a ∈ t) (q := fun b ↦ b ∈ t) (fun _ ↦ Iff.rfl)
  rw [Nat.card_congr e.symm]
  exact card_sigma_eq_mul (fun _ ↦ inferInstance) c (fun b ↦ hc b)

variable {G : Type*} [Group G] {X : Type*} [MulAction G X]

theorem card_fiber_smul_eq (x : X) (g₀ : G) :
    Nat.card {g : G // g • x = g₀ • x} = Nat.card (stabilizer G x) := by
  let t : Set X := {g₀ • x}
  have hsub : t ⊆ orbit G x := Set.singleton_subset_iff.mpr (mem_orbit x g₀)
  calc
    _ = Nat.card {g : G // g • x ∈ t} :=
      Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ Set.mem_singleton_iff.symm)
    _ = _ := by
      rw [natCard_smul_mem_of_subset_orbit x t hsub, Nat.card_coe_set_eq t, Set.ncard_singleton,
        one_mul]

theorem card_smul_mem_eq [Finite G] (H : Subgroup G) (x : X) (B : Set X) :
    Nat.card {h : H // (h : G) • x ∈ B} = (orbit H x ∩ B).ncard * Nat.card (stabilizer H x) := by
  let t := orbit H x ∩ B
  calc
    _ = Nat.card {h : H // h • x ∈ t} :=
      Nat.card_congr (Equiv.subtypeEquivRight fun h ↦
        ⟨fun hB ↦ ⟨mem_orbit x h, hB⟩, And.right⟩)
    _ = _ := by
      rw [natCard_smul_mem_of_subset_orbit x t Set.inter_subset_left, Nat.card_coe_set_eq t]

/-- Count pairs of subgroup elements taking two points to the same point. -/
theorem card_pair_set [Finite G] (H₁ H₂ : Subgroup G) (x₁ x₂ : X) :
    Nat.card {p : H₁ × H₂ // (p.1 : G) • x₁ = (p.2 : G) • x₂} =
      (orbit H₁ x₁ ∩ orbit H₂ x₂).ncard * Nat.card (stabilizer H₂ x₂)
        * Nat.card (stabilizer H₁ x₁) := by
  let e₁ := (orbitProdStabilizerEquivGroup H₁ x₁).symm
  let e₂ := (orbitProdStabilizerEquivGroup H₂ x₂).symm
  let source := (orbit H₁ x₁ × stabilizer H₁ x₁) × (orbit H₂ x₂ × stabilizer H₂ x₂)
  let pairs : {p : H₁ × H₂ // (p.1 : G) • x₁ = (p.2 : G) • x₂} ≃
      {p : source // (p.1.1 : X) = (p.2.1 : X)} :=
    (Equiv.prodCongr e₁ e₂).subtypeEquiv fun p ↦ by
      change (p.1 : G) • x₁ = (p.2 : G) • x₂ ↔ ((e₁ p.1).1 : X) = ((e₂ p.2).1 : X)
      rw [orbitStabilizer_symm_fst x₁ p.1, orbitStabilizer_symm_fst x₂ p.2]
      rfl
  let t := orbit H₁ x₁ ∩ orbit H₂ x₂
  let split : {p : source // (p.1.1 : X) = (p.2.1 : X)} ≃
      t × (stabilizer H₂ x₂ × stabilizer H₁ x₁) := {
    toFun p := (⟨p.val.1.1, p.val.1.1.property, p.property.symm ▸ p.val.2.1.property⟩, p.val.2.2,
      p.val.1.2)
    invFun p := ⟨((⟨p.1, p.1.property.1⟩, p.2.2), (⟨p.1, p.1.property.2⟩, p.2.1)), rfl⟩
    left_inv p := Subtype.ext (Prod.ext rfl (Prod.ext (Subtype.ext p.property) rfl))
    right_inv _ := rfl
  }
  rw [Nat.card_congr (pairs.trans split), Nat.card_prod, Nat.card_prod, Nat.card_coe_set_eq t,
    mul_assoc]

end S11Orbit

theorem _root_.MulAction.ncard_orbit_inter_orbit_mul_card {G : Type*} [Group G] {X : Type*}
  [MulAction G X] [Finite G] [MulAction.IsPretransitive G X] (H₁ H₂ : Subgroup G) (hprod : ∀ g : G,
  ∃ h₁ ∈ H₁, ∃ h₂ ∈ H₂, g = h₁ * h₂) (x₁ x₂ : X) :
    (MulAction.orbit H₁ x₁ ∩ MulAction.orbit H₂ x₂).ncard * Nat.card X = (MulAction.orbit H₁
      x₁).ncard * (MulAction.orbit H₂ x₂).ncard := by
  let A := orbit H₁ x₁
  let B := orbit H₂ x₂
  let T := A ∩ B
  let : Finite A := (Set.finite_range (fun a : H₁ ↦ a • x₁)).to_subtype
  let R (g : G) := {u : A // g • (u : X) ∈ B}
  let F (p : A × B) := {g : G // g • (p.1 : X) = (p.2 : X)}
  have stable (H : Subgroup G) (a : H) {x y : X} (hx : x ∈ orbit H y) :
      (a : G) • x ∈ orbit H y := by
    obtain ⟨b, rfl⟩ := hx
    exact ⟨a * b, mul_smul a b y⟩
  have hrow (g : G) : Nat.card (R g) = Nat.card T := by
    obtain ⟨a, ha, b, hb, hab⟩ := hprod g⁻¹
    let α : H₁ := ⟨a, ha⟩
    let β : H₂ := ⟨b, hb⟩
    have hg : g = (β : G)⁻¹ * (α : G)⁻¹ := by
      change g = b⁻¹ * a⁻¹
      rw [← mul_inv_rev, ← hab, inv_inv]
    have heq (x : X) : (α : G)⁻¹ • x = (β : G) • (g • x) := by
      rw [hg, mul_smul, smul_inv_smul]
    apply Nat.card_congr
    refine {
      toFun := fun u ↦ ⟨(α : G)⁻¹ • (u.val : X),
        stable H₁ α⁻¹ u.val.property, heq _ ▸ stable H₂ β u.property⟩
      invFun := fun v ↦ ⟨⟨(α : G) • (v : X), stable H₁ α v.property.1⟩, ?_⟩
      left_inv := fun u ↦ Subtype.ext (Subtype.ext (smul_inv_smul (α : G) _))
      right_inv := fun v ↦ Subtype.ext (inv_smul_smul (α : G) _)
    }
    change g • ((α : G) • (v : X)) ∈ B
    rw [hg, mul_smul, inv_smul_smul]
    exact stable H₂ β⁻¹ v.property.2
  let exchange : (Σ g, R g) ≃ (Σ p, F p) := {
    toFun := fun ⟨g, u, hu⟩ ↦ ⟨(u, ⟨g • (u : X), hu⟩), g, rfl⟩
    invFun := fun ⟨(u, v), g, hg⟩ ↦ ⟨g, u, hg.symm ▸ v.property⟩
    left_inv := fun _ ↦ rfl
    right_inv := by
      rintro ⟨⟨u, v, hv⟩, g, hg⟩
      change g • (u : X) = v at hg
      subst v
      rfl
  }
  let S := stabilizer G x₁
  have hcol (p : A × B) : Nat.card (F p) = Nat.card S := by
    obtain ⟨r, hr⟩ := exists_smul_eq G x₁ (p.1 : X)
    obtain ⟨s, hs⟩ := exists_smul_eq G x₁ (p.2 : X)
    let e : F p ≃ {g : G // g • x₁ = s • x₁} := (Equiv.mulRight r).subtypeEquiv fun g ↦ by
      change (g • (p.1 : X) = (p.2 : X)) ↔ (g * r) • x₁ = s • x₁
      rw [mul_smul, hr, hs]
    exact (Nat.card_congr e).trans (S11Orbit.card_fiber_smul_eq x₁ s)
  have hG : Nat.card G = Nat.card X * Nat.card S := by
    rw [← index_stabilizer_of_transitive G x₁, Subgroup.index_mul_card]
  have hc : Nat.card G * Nat.card T = Nat.card (A × B) * Nat.card S := by
    rw [← S11Orbit.card_sigma_eq_mul (fun g : G ↦ inferInstanceAs (Finite (R g))) _ hrow,
      Nat.card_congr exchange]
    exact S11Orbit.card_sigma_eq_mul (fun p : A × B ↦ inferInstanceAs (Finite (F p))) _ hcol
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := S))
  rw [hG, Nat.card_prod, Nat.card_coe_set_eq A, Nat.card_coe_set_eq B, Nat.card_coe_set_eq T,
    mul_right_comm, mul_comm (Nat.card X)] at hc
  exact hc

end AlgebraicCurves.Foundations.Algebra.Proofs.MulAction_ncard_orbit_inter_orbit_mul_card
