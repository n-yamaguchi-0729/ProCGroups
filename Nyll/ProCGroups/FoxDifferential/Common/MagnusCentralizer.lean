/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FoxDifferential.Common.CrossedDifferential
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Algebra.Module.Torsion.Free
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Tactic.Abel

/-!
# Algebraic steps in the genus-zero free-metabelian argument

These are algebraic statements about an actual crossed homomorphism and an exact pair.
-/

@[expose] public section

namespace FoxDifferential

/-- Infinite-order units have no nonzero fixed vectors in a positive-weight torsion-free module. -/
theorem eq_zero_of_positive_weight_fixed
    {R M : Type*} [CommRing R] [IsDomain R] [AddCommGroup M] [Module R M]
    [Module.IsTorsionFree R M]
    (q : Rˣ) (hq : ¬ IsOfFinOrder q) (n : ℕ) (hn : 0 < n)
    (w : M) (hw : (q : R) ^ n • w = w) : w = 0 := by
  have hpow : (q : R) ^ n ≠ 1 := by
    intro h
    apply hq
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, ?_⟩
    apply Units.ext
    exact h
  have hz : ((q : R) ^ n - 1) • w = 0 := by
    rw [sub_smul, one_smul, hw, sub_self]
  exact (smul_eq_zero_iff_right (sub_ne_zero.mpr hpow)).mp hz

/-- The two weights appearing in the Fox argument cannot agree on a nonzero vector. -/
theorem eq_zero_of_successor_weight_eq
    {R M : Type*} [CommRing R] [IsDomain R] [AddCommGroup M] [Module R M]
    [Module.IsTorsionFree R M]
    (q : Rˣ) (hq : ¬ IsOfFinOrder q) (n : ℕ) (hn : 0 < n)
    (w : M) (hw : (q : R) ^ (n + 1) • w = (q : R) • w) : w = 0 := by
  apply eq_zero_of_positive_weight_fixed q hq n hn w
  apply (smul_right_injective M (Units.ne_zero q))
  calc
    (q : R) • ((q : R) ^ n • w) = (q : R) ^ (n + 1) • w := by
      rw [smul_smul, mul_comm, pow_succ]
    _ = (q : R) • w := hw

/-- In a faithful scalar Magnus representation over a torsion-free module, the coefficient
character is injective on the centralizer of an element with nontrivial coefficient. -/
theorem eq_of_commute_of_scalarCrossedHom_coeff_eq
    {R G A : Type*} [CommRing R] [IsDomain R] [Group G]
    [AddCommGroup A] [Module R A] [Module.IsTorsionFree R A]
    (coeff : G →* R) (d : ScalarCrossedHom coeff A)
    (hfaithful : Function.Injective (fun g : G => (d g, coeff g)))
    (x : G) (hx : coeff x ≠ 1)
    {c e : G} (hc : Commute c x) (he : Commute e x)
    (hcoeff : coeff c = coeff e) : c = e := by
  have hcD : d c + coeff c • d x = d x + coeff x • d c := by
    simpa only [ScalarCrossedHom.map_mul] using congrArg d hc.eq
  have heD : d e + coeff e • d x = d x + coeff x • d e := by
    simpa only [ScalarCrossedHom.map_mul] using congrArg d he.eq
  have hz : (coeff x - 1) • (d c - d e) = 0 := by
    calc
      (coeff x - 1) • (d c - d e) =
          ((d x + coeff x • d c) - (d x + coeff x • d e)) - (d c - d e) := by
        rw [smul_sub, sub_smul, sub_smul, one_smul, one_smul]
        abel
      _ = ((d c + coeff c • d x) - (d e + coeff e • d x)) - (d c - d e) := by
        rw [← hcD, ← heD]
      _ = 0 := by
        rw [hcoeff]
        abel
  have hD : d c = d e :=
    sub_eq_zero.mp ((smul_eq_zero_iff_right (sub_ne_zero.mpr hx)).mp hz)
  exact hfaithful (Prod.ext hD hcoeff)

/-- Exactness removes a principal Fox-vector difference by conjugation in the coefficient kernel.
For the Blanchfield--Lyndon sequence, the boundary is the row `(a_i - 1)` and the scalar here
is the distinguished generator's coordinate. -/
theorem exists_kernel_conjugator_of_scalarCrossedHom_difference
    {R G A : Type*} [CommRing R] [IsDomain R] [Group G]
    [AddCommGroup A] [Module R A]
    (coeff : G →* R) (d : ScalarCrossedHom coeff A) (boundary : A →ₗ[R] R)
    (hfaithful : Function.Injective (fun g : G => (d g, coeff g)))
    (hboundary : ∀ g : G, boundary (d g) = coeff g - 1)
    (hexact : Function.Exact
      (d.restrictTrivialSubgroupAddMonoidHom coeff.ker (fun c => c.property)) boundary)
    (x z : G) (hx : coeff x ≠ 1) (hab : coeff z = coeff x)
    (v : A) (hdiff : d z - d x = (coeff x - 1) • v) :
    ∃ c : G, coeff c = 1 ∧ c * z * c⁻¹ = x := by
  have hboundary_smul : boundary ((coeff x - 1) • v) = 0 := by
    rw [← hdiff, map_sub, hboundary z, hboundary x, hab, sub_self]
  have hboundary_v : boundary v = 0 := by
    rw [map_smul, smul_eq_mul] at hboundary_smul
    exact (mul_eq_zero.mp hboundary_smul).resolve_left (sub_ne_zero.mpr hx)
  obtain ⟨c, hc⟩ := (hexact v).mp hboundary_v
  let cG : G := (Additive.toMul c : coeff.ker)
  have hcoeffc : coeff cG = 1 := (Additive.toMul c).property
  have hcoeffcinv : coeff cG⁻¹ = 1 := coeff.ker.inv_mem hcoeffc
  have hdc : d cG = v := hc
  have hconjCoeff : coeff (cG * z * cG⁻¹) = coeff x := by
    rw [map_mul, map_mul, hcoeffc, hcoeffcinv, one_mul, mul_one, hab]
  have hconjD : d (cG * z * cG⁻¹) = d x := by
    rw [ScalarCrossedHom.map_conj, hcoeffc, hconjCoeff, one_smul, hdc]
    calc
      v + d z - coeff x • v = d z - (coeff x - 1) • v := by
        rw [sub_smul, one_smul]
        abel
      _ = d x := by
        rw [← hdiff]
        abel
  exact ⟨cG, hcoeffc, hfaithful (Prod.ext hconjD hconjCoeff)⟩

/-- Two basis directions detect a central element through one Fox coordinate. This avoids a
separate global center-freeness theorem once the same faithful Magnus model is available. -/
theorem eq_one_of_commute_of_scalarCrossedHom_separating_coordinate
    {R G A : Type*} [CommRing R] [IsDomain R] [Group G]
    [AddCommGroup A] [Module R A] [Module.IsTorsionFree R A]
    (coeff : G →* R) (d : ScalarCrossedHom coeff A)
    (hfaithful : Function.Injective (fun g : G => (d g, coeff g)))
    (coordinate : A →ₗ[R] R) (x y : G) (hx : coeff x ≠ 1)
    (hcoordinate_x : coordinate (d x) = 0) (hcoordinate_y : coordinate (d y) = 1)
    {c : G} (hcx : Commute c x) (hcy : Commute c y) : c = 1 := by
  have hcx_coordinate : coordinate (d c) = coeff x * coordinate (d c) := by
    simpa only [ScalarCrossedHom.map_mul, map_add, map_smul, hcoordinate_x,
      smul_zero, smul_eq_mul, mul_zero, add_zero, zero_add] using
      congrArg coordinate (congrArg d hcx.eq)
  have hcoordinate_c : coordinate (d c) = 0 := by
    have hz : (coeff x - 1) * coordinate (d c) = 0 := by
      rw [sub_mul, one_mul, ← hcx_coordinate, sub_self]
    exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hx)
  have hcoeff_c : coeff c = 1 := by
    simpa only [ScalarCrossedHom.map_mul, map_add, map_smul, hcoordinate_y,
      hcoordinate_c, smul_eq_mul, mul_one, mul_zero, zero_add, add_zero] using
      congrArg coordinate (congrArg d hcy.eq)
  exact eq_of_commute_of_scalarCrossedHom_coeff_eq coeff d hfaithful x hx
    hcx (Commute.one_left x) (hcoeff_c.trans (map_one coeff).symm)

end FoxDifferential
