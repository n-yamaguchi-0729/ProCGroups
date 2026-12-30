/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Submodule.LinearMap
import Mathlib.Algebra.Group.Hom.End
import Mathlib.Algebra.Ring.GeomSum
import StacksFrontier.GroupTheory.TorsionOfDivisible
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.GroupTheory.Coset.Basic
public import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.Torsion
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith.Frontend

/-! # Bounds on torsion from fixed-point counts

Over the field with ℓ elements, the fixed points of the ℓ-power iterates are the kernels
of the powers of the endomorphism minus the identity. After the first torsion layer is
finite, divisibility controls the sizes of the higher layers, and fixed-point growth
bounds the size of the first layer.
-/

@[expose] public section

namespace AddCommGroup

open Function

private theorem exists_linear_lt_pow (q : ℕ) (hq : 2 ≤ q) (r c : ℕ) :
    ∃ k : ℕ, r * k + c < q ^ k := by
  let n := r + c + 1
  have hr : r + 1 ≤ n := by
    dsimp [n]
    omega
  have hc : c ≤ n := by
    dsimp [n]
    omega
  have hmul := Nat.mul_le_mul_right (2 * n) hr
  refine ⟨2 * n, lt_of_lt_of_le ?_
    ((Nat.two_mul_sq_add_one_le_two_pow_two_mul n).trans (Nat.pow_le_pow_left hq _))⟩
  nlinarith

section VectorSpace

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

variable [Finite K]

private theorem finite_of_exhaust_ker_pow (ν : V →ₗ[K] V) (r c : ℕ)
    (hexh : ∀ x : V, ∃ k : ℕ, (ν ^ Nat.card K ^ k) x = 0)
    (hfin : ∀ k : ℕ, Finite (LinearMap.ker (ν ^ Nat.card K ^ k)))
    (hle : ∀ k : ℕ, Nat.card (LinearMap.ker (ν ^ Nat.card K ^ k)) ≤ Nat.card K ^ (r * k + c)) :
    Finite V := by
  let q := Nat.card K
  have hq : 1 < q := Finite.one_lt_card
  obtain ⟨k, hk⟩ := exists_linear_lt_pow q hq r c
  let W := LinearMap.ker (ν ^ q ^ k)
  have : Finite W := hfin k
  have : Module.Finite K W := Module.Finite.of_finite
  let d := Module.finrank K W
  have hcard : q ^ d ≤ q ^ (r * k + c) := by
    change q ^ Module.finrank K W ≤ q ^ (r * k + c)
    rw [← Module.natCard_eq_pow_finrank (K := K) (V := W)]
    exact hle k
  have hd : d < q ^ k := ((Nat.pow_le_pow_iff_right hq).mp hcard).trans_lt hk
  have hν : ∀ x ∈ W, ν x ∈ W := by
    intro x hx
    change (ν ^ q ^ k) (ν x) = 0
    rw [← mul_apply_eq_comp (ν ^ q ^ k) ν x, (Commute.pow_self ν (q ^ k)).eq, mul_apply_eq_comp,
      LinearMap.mem_ker.mp hx, map_zero]
  let v : Module.End K W := ν.restrict hν
  have hpow (n : ℕ) (x : W) : (((v ^ n) x : W) : V) = (ν ^ n) (x : V) := by
    change (((ν.restrict hν) ^ n) x : W).val = _
    rw [Module.End.pow_restrict, LinearMap.coe_restrict_apply]
  have hW : W ≤ LinearMap.ker (ν ^ d) := by
    intro x hx
    let y : W := ⟨x, hx⟩
    have hy : y ∈ LinearMap.ker (v ^ q ^ k) := LinearMap.mem_ker.mpr
      (Subtype.ext ((hpow (q ^ k) y).trans (LinearMap.mem_ker.mp hx)))
    have hy' := Module.End.ker_pow_le_ker_pow_finrank v (q ^ k) hy
    exact LinearMap.mem_ker.mpr ((hpow d y).symm.trans
      (congrArg Subtype.val (LinearMap.mem_ker.mp hy')))
  have hstab : LinearMap.ker (ν ^ d) = LinearMap.ker (ν ^ (d + 1)) :=
    le_antisymm (ν.iterateKer.monotone (Nat.le_succ d))
      ((ν.iterateKer.monotone (Nat.succ_le_of_lt hd)).trans hW)
  refine Finite.of_surjective (fun x : W ↦ (x : V)) fun x ↦ ?_
  obtain ⟨j, hj⟩ := hexh x
  have hx : x ∈ LinearMap.ker (ν ^ (d + q ^ j)) :=
    ν.iterateKer.monotone (Nat.le_add_left (q ^ j) d) (LinearMap.mem_ker.mpr hj)
  rw [← Module.End.ker_pow_constant hstab (q ^ j)] at hx
  exact ⟨⟨x, ν.iterateKer.monotone hd.le hx⟩, rfl⟩

end VectorSpace

section Torsion

variable {A : Type*} [AddCommGroup A]

private abbrev layer (A : Type*) [AddCommGroup A] (ℓ n : ℕ) : AddSubgroup A :=
  AddSubgroup.torsionBy A ((ℓ ^ n : ℕ) : ℤ)

private theorem mem_layer {ℓ n : ℕ} {x : A} : x ∈ layer A ℓ n ↔ ℓ ^ n • x = 0 :=
  AddSubgroup.torsionBy.nsmul_iff

private theorem layer_le_component {ℓ n : ℕ} :
    layer A ℓ n ≤ AddCommGroup.primaryComponent A ℓ :=
  fun _ hx ↦ AddCommGroup.mem_primaryComponent.mpr ⟨n, mem_layer.mp hx⟩

private theorem fixed_at_larger_power (τ : A →+ A) {ℓ i j : ℕ} {x : A} (hij : i ≤ j)
    (hx : (⇑τ)^[ℓ ^ i] x = x) : (⇑τ)^[ℓ ^ j] x = x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [pow_add, iterate_mul]
  exact iterate_fixed hx _

private theorem fixed_on_layer (τ : A →+ A) {ℓ i : ℕ}
    (h : ∀ x ∈ layer A ℓ 1, (⇑τ)^[ℓ ^ i] x = x) (n : ℕ) :
    ∀ x ∈ layer A ℓ (n + 1), (⇑τ)^[ℓ ^ (i + n)] x = x := by
  induction n with
  | zero => simpa only [Nat.add_zero] using h
  | succ n ih =>
    intro x hx
    let σ : AddMonoid.End A := (show AddMonoid.End A from τ) ^ (ℓ ^ (i + n))
    have hσ : ⇑σ = (⇑τ)^[ℓ ^ (i + n)] := rfl
    have hx' : ℓ • x ∈ layer A ℓ (n + 1) := by
      rw [mem_layer, ← mul_smul, ← pow_succ]
      exact mem_layer.mp hx
    let δ : AddMonoid.End A := σ - 1
    have hδ : ℓ • δ x = 0 := by
      change ℓ • (σ x - x) = 0
      rw [smul_sub, ← map_nsmul, hσ, ih _ hx', sub_self]
    have hfixδ : σ (δ x) = δ x := by
      have hm : δ x ∈ layer A ℓ 1 := mem_layer.mpr (by rwa [pow_one])
      rw [hσ]
      exact fixed_at_larger_power τ (Nat.le_add_right i n) (h _ hm)
    have hσpow (j : ℕ) : (σ ^ j) (δ x) = δ x := iterate_fixed hfixδ j
    have hg : ((∑ j ∈ Finset.range ℓ, σ ^ j) * δ) x = 0 := by
      change (∑ j ∈ Finset.range ℓ, σ ^ j) (δ x) = 0
      let ev : AddMonoid.End A →+ A := {
        toFun := fun f ↦ f (δ x)
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl
      }
      have hsum := map_sum ev (fun j : ℕ ↦ σ ^ j) (Finset.range ℓ)
      change (∑ j ∈ Finset.range ℓ, σ ^ j) (δ x) = ∑ j ∈ Finset.range ℓ, (σ ^ j) (δ x) at hsum
      rw [hsum]
      simp only [hσpow, Finset.sum_const, Finset.card_range, hδ]
    have hgeom : (∑ j ∈ Finset.range ℓ, σ ^ j) * δ = σ ^ ℓ - 1 :=
      geom_sum_mul σ ℓ
    rw [hgeom] at hg
    change (σ ^ ℓ) x - x = 0 at hg
    rw [← Nat.add_assoc, pow_succ, iterate_mul, ← hσ]
    exact sub_eq_zero.mp hg

private theorem card_layer {ℓ : ℕ} (hp : ℓ.Prime)
    (hdiv : ∀ x ∈ AddCommGroup.primaryComponent A ℓ, ∃ y : A, ℓ • y = x)
    (f : ℕ) (hf : Nat.card (layer A ℓ 1) = ℓ ^ f) (n : ℕ) :
    Nat.card (layer A ℓ n) = ℓ ^ (f * n) := by
  let P := AddCommGroup.primaryComponent A ℓ
  let e (i : ℕ) : AddSubgroup.torsionBy P ((ℓ ^ i : ℕ) : ℤ) ≃ layer A ℓ i := {
    toFun := fun x ↦ ⟨x.val, mem_layer.mpr (congrArg Subtype.val
      (AddSubgroup.torsionBy.nsmul_iff.mp x.property))⟩
    invFun := fun x ↦ ⟨⟨x.val, layer_le_component x.property⟩,
      AddSubgroup.torsionBy.nsmul_iff.mpr (Subtype.ext (mem_layer.mp x.property))⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
  }
  have hsurj : Function.Surjective (fun x : P ↦ ℓ • x) := by
    intro x
    obtain ⟨y, hy⟩ := hdiv x x.property
    obtain ⟨j, hj⟩ := AddCommGroup.mem_primaryComponent.mp x.property
    exact ⟨⟨y, AddCommGroup.mem_primaryComponent.mpr ⟨j + 1, by rw [pow_succ, mul_smul, hy, hj]⟩⟩,
      Subtype.ext hy⟩
  have hlift (i : ℕ) : Function.Surjective (fun x : P ↦ ℓ ^ i • x) := by
    induction i with
    | zero =>
      intro x
      exact ⟨x, by change ℓ ^ 0 • x = x; rw [pow_zero, one_nsmul]⟩
    | succ i ih =>
      intro x
      obtain ⟨y, hy⟩ := ih x
      obtain ⟨z, hz⟩ := hsurj y
      change ℓ ^ i • y = x at hy
      change ℓ • z = y at hz
      exact ⟨z, by change ℓ ^ (i + 1) • z = x; rw [pow_succ, mul_smul, hz, hy]⟩
  obtain ⟨b⟩ := nonempty_torsionBy_addEquiv_of_divisible_of_card (G := P) (N := f)
    (pow_ne_zero n hp.ne_zero) (hlift n) (fun p hp' hd ↦ by
      have heq : p = ℓ := ((hp.dvd_iff_eq hp'.ne_one).mp (hp'.dvd_of_dvd_pow hd)).symm
      subst p
      simpa only [pow_one] using (Nat.card_congr (e 1)).trans hf)
  have hb : Nat.card (AddSubgroup.torsionBy P ((ℓ ^ n : ℕ) : ℤ)) =
      Nat.card (Fin f → ZMod (ℓ ^ n)) := Nat.card_congr b.toEquiv
  rw [← Nat.card_congr (e n), hb, Nat.card_fun, Nat.card_fin, Nat.card_zmod, ← pow_mul, mul_comm n]

private theorem finite_first_layer (ℓ : ℕ) [hℓ : Fact ℓ.Prime]
    [Module (ZMod ℓ) (AddSubgroup.torsionBy A (ℓ : ℤ))] (τ : A →+ A) (r c : ℕ)
    (hexh : ∀ x ∈ AddCommGroup.primaryComponent A ℓ, ∃ k : ℕ, (⇑τ)^[ℓ ^ k] x = x)
    (hfix : ∀ k : ℕ,
      Finite {x : A // x ∈ AddCommGroup.primaryComponent A ℓ ∧ (⇑τ)^[ℓ ^ k] x = x} ∧
      Nat.card {x : A // x ∈ AddCommGroup.primaryComponent A ℓ ∧ (⇑τ)^[ℓ ^ k] x = x} ≤
        ℓ ^ (r * k + c)) :
    Finite (AddSubgroup.torsionBy A (ℓ : ℤ)) := by
  let W := AddSubgroup.torsionBy A (ℓ : ℤ)
  have hprimary : W ≤ AddCommGroup.primaryComponent A ℓ := by
    intro x hx
    exact AddCommGroup.mem_primaryComponent.mpr ⟨1, by
      rw [pow_one]
      exact AddSubgroup.torsionBy.nsmul_iff.mp hx⟩
  by_cases hV : Subsingleton W
  · infer_instance
  have : Nontrivial W := not_subsingleton_iff_nontrivial.mp hV
  have : NeZero ℓ := ⟨hℓ.out.ne_zero⟩
  let σ : AddMonoid.End W :=
    (τ.comp W.subtype).codRestrict W fun x ↦ AddSubgroup.torsionBy.nsmul_iff.mpr (by
      change ℓ • τ (x : A) = 0
      rw [← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.mp x.property, map_zero])
  let T : Module.End (ZMod ℓ) W := σ.toZModLinearMap ℓ
  let ν := T - 1
  have : CharP (Module.End (ZMod ℓ) W) ℓ :=
    charP_of_injective_algebraMap (algebraMap (ZMod ℓ) (Module.End (ZMod ℓ) W)).injective ℓ
  have hsemiconj : Function.Semiconj (fun x : W ↦ (x : A)) T τ := fun _ ↦ rfl
  have hker (k : ℕ) (x : W) :
      (ν ^ ℓ ^ k) x = 0 ↔ (⇑τ)^[ℓ ^ k] (x : A) = (x : A) := by
    change ((T - 1) ^ ℓ ^ k) x = 0 ↔ _
    rw [sub_pow_char_pow_of_commute ℓ k (Commute.one_right T), one_pow,
      LinearMap.sub_apply, one_apply_eq_self, sub_eq_zero, pow_apply_eq_iterate,
      ← hsemiconj.iterate_right (ℓ ^ k) x]
    exact ⟨fun h ↦ congrArg Subtype.val h, Subtype.ext⟩
  let embed (k : ℕ) : LinearMap.ker (ν ^ ℓ ^ k) ↪
      {x : A // x ∈ AddCommGroup.primaryComponent A ℓ ∧ (⇑τ)^[ℓ ^ k] x = x} :=
    ⟨fun x ↦ ⟨(x : W), hprimary (x : W).property,
      (hker k _).mp (LinearMap.mem_ker.mp x.property)⟩,
      fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun x : {x : A //
        x ∈ AddCommGroup.primaryComponent A ℓ ∧ (⇑τ)^[ℓ ^ k] x = x} ↦ (x : A)) h))⟩
  refine finite_of_exhaust_ker_pow (K := ZMod ℓ) ν r c ?_ ?_ ?_
  · intro x
    obtain ⟨k, hk⟩ := hexh x (hprimary x.property)
    exact ⟨k, by rw [Nat.card_zmod]; exact (hker k x).mpr hk⟩
  · intro k
    rw [Nat.card_zmod]
    have : Finite {x : A // x ∈ AddCommGroup.primaryComponent A ℓ ∧ (⇑τ)^[ℓ ^ k] x = x} :=
      (hfix k).1
    exact Finite.of_injective _ (embed k).injective
  · intro k
    rw [Nat.card_zmod]
    have : Finite {x : A // x ∈ AddCommGroup.primaryComponent A ℓ ∧ (⇑τ)^[ℓ ^ k] x = x} :=
      (hfix k).1
    exact (Nat.card_le_card_of_injective _ (embed k).injective).trans (hfix k).2

end Torsion

theorem finite_and_natCard_torsionBy_le_of_natCard_fixed_primaryComponent_le_of_divisible
    {A : Type*} [AddCommGroup A] (ℓ : ℕ) [Fact ℓ.Prime] (r : ℕ) (τ : A →+ A)
    (hexh : ∀ x ∈ AddCommGroup.primaryComponent A ℓ, ∃ k : ℕ, (⇑τ)^[ℓ ^ k] x = x)
    (hfix : ∃ c : ℕ, ∀ k : ℕ,
      Finite {x : A // x ∈ AddCommGroup.primaryComponent A ℓ ∧ (⇑τ)^[ℓ ^ k] x = x} ∧
      Nat.card {x : A // x ∈ AddCommGroup.primaryComponent A ℓ ∧ (⇑τ)^[ℓ ^ k] x = x} ≤
        ℓ ^ (r * k + c))
    (hdiv : ∀ x ∈ AddCommGroup.primaryComponent A ℓ, ∃ y : A, ℓ • y = x) :
    Finite (Submodule.torsionBy ℤ A (ℓ : ℤ)) ∧
      Nat.card (Submodule.torsionBy ℤ A (ℓ : ℤ)) ≤ ℓ ^ r := by
  obtain ⟨c, hc⟩ := hfix
  let W := AddSubgroup.torsionBy A (ℓ : ℤ)
  let : Module (ZMod ℓ) W := AddSubgroup.torsionBy.zmodModule (A := A) (n := ℓ)
  have : Finite W := finite_first_layer ℓ τ r c hexh hc
  have : Module.Finite (ZMod ℓ) W := Module.Finite.of_finite
  have hW : layer A ℓ 1 = W := by
    change AddSubgroup.torsionBy A ((ℓ ^ 1 : ℕ) : ℤ) = AddSubgroup.torsionBy A (ℓ : ℤ)
    rw [pow_one]
  have hprimary : W ≤ AddCommGroup.primaryComponent A ℓ := by
    rw [← hW]
    exact layer_le_component
  change Finite W ∧ Nat.card W ≤ ℓ ^ r
  refine ⟨inferInstance, ?_⟩
  classical
  choose bound hbound using fun x : W ↦ hexh x (hprimary x.property)
  let : Fintype W := Fintype.ofFinite W
  let firstFix := Finset.univ.sup bound
  have hfixed : ∀ x ∈ layer A ℓ 1, (⇑τ)^[ℓ ^ firstFix] x = x := by
    rw [hW]
    intro x hx
    exact fixed_at_larger_power τ (Finset.le_sup (f := bound) (Finset.mem_univ ⟨x, hx⟩))
      (hbound ⟨x, hx⟩)
  let d := Module.finrank (ZMod ℓ) W
  have hcard : Nat.card W = ℓ ^ d := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod ℓ) (V := W), Nat.card_zmod]
  rw [hcard]
  suffices hd : d ≤ r from Nat.pow_le_pow_right (Fact.out : ℓ.Prime).pos hd
  by_contra! hd
  let n := r * firstFix + c
  let Fixed := {y : A // y ∈ AddCommGroup.primaryComponent A ℓ ∧ (⇑τ)^[ℓ ^ (firstFix + n)] y = y}
  let embed : layer A ℓ (n + 1) ↪ Fixed :=
    ⟨fun x ↦ ⟨x, layer_le_component x.property, fixed_on_layer τ hfixed n x x.property⟩,
      fun _ _ h ↦ Subtype.ext (congrArg (fun x : Fixed ↦ (x : A)) h)⟩
  have : Finite Fixed := (hc (firstFix + n)).1
  have hgrowth := (Nat.card_le_card_of_injective embed embed.injective).trans (hc (firstFix + n)).2
  rw [card_layer (Fact.out : ℓ.Prime) hdiv d (hW ▸ hcard) (n + 1)] at hgrowth
  have h := (Nat.mul_le_mul_right (n + 1) (Nat.succ_le_of_lt hd)).trans
    ((Nat.pow_le_pow_iff_right (Fact.out : ℓ.Prime).one_lt).mp hgrowth)
  simp only [Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one] at h
  omega

end AddCommGroup
