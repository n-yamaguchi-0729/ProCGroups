/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Coset.Basic

/-! # Cyclic traces in finite group algebras -/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace MonoidAlgebra

variable {R G H : Type*} [Ring R] [Group G] [Group H]

private theorem coeff_mapDomainRingHom_apply_sum_fiber
    [Fintype G] [DecidableEq H] (f : G →* H) (x : MonoidAlgebra R G) (a : G) :
    (mapDomainRingHom R f x).coeff (f a) =
      ∑ z : {z : G // f z = f a}, x.coeff z.val := by
  classical
  change (x.coeff.mapDomain f) (f a) = _
  rw [Finsupp.mapDomain_apply_eq_sum]
  calc
    _ = ∑ z ∈ Finset.univ.filter (fun y : G => f y = f a), x.coeff z := by
      apply Finset.sum_subset
      · intro z hz
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, (Finset.mem_filter.mp hz).2⟩
      · intro z hz hns
        exact Finsupp.notMem_support_iff.mp
          (fun hm => hns (Finset.mem_filter.mpr ⟨hm, (Finset.mem_filter.mp hz).2⟩))
    _ = _ := Finset.sum_subtype _ (fun z => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]) x.coeff

private theorem coeff_pow_mul_eq_of_leftInvariant
    (a : G) (x : MonoidAlgebra R G) (hx : of R G a * x = x) (m : ℕ) (z : G) :
    x.coeff (a ^ m * z) = x.coeff z := by
  have h (y : G) : x.coeff (a * y) = x.coeff y := by
    have h := congrArg (fun t : MonoidAlgebra R G => t.coeff (a * y)) hx
    rw [of_apply, coeff_single_mul_apply, inv_mul_cancel_left, one_mul] at h
    exact h.symm
  induction m with
  | zero => rw [pow_zero, one_mul]
  | succ m hm => rw [pow_succ', mul_assoc, h, hm]

private def quotientFiberEquivSubgroup (N : Subgroup G) [N.Normal] (a : G) :
    N ≃ {z : G // QuotientGroup.mk' N z = QuotientGroup.mk' N a} := by
  let q := QuotientGroup.mk' N
  have h (z : N) : q z.val = 1 := (QuotientGroup.eq_one_iff _).mpr z.property
  refine ⟨fun z => ⟨z.val * a, by rw [map_mul, h, one_mul]⟩, fun y => ⟨y.val * a⁻¹, ?_⟩,
    fun z => Subtype.ext (mul_inv_cancel_right z.val a),
    fun z => Subtype.ext (inv_mul_cancel_right z.val a)⟩
  apply (QuotientGroup.eq_one_iff _).mp
  change q (y.val * a⁻¹) = 1
  rw [map_mul, map_inv, y.property, mul_inv_cancel]

/-- Summing an invariant group-algebra coefficient over cosets of a
cyclic subgroup gives zero when the subgroup order vanishes in the
coefficient ring. -/
theorem mapDomainRingHom_quotient_zpowers_eq_zero_of_leftInvariant
    [Finite G] (a : G) [(Subgroup.zpowers a).Normal]
    (x : MonoidAlgebra R G) (hx : of R G a * x = x) (hn : (orderOf a : R) = 0) :
    mapDomainRingHom R (QuotientGroup.mk' (Subgroup.zpowers a)) x = 0 := by
  classical
  let : Fintype G := Fintype.ofFinite G
  let N := Subgroup.zpowers a
  let q := QuotientGroup.mk' N
  apply ext
  apply Finsupp.ext
  intro z
  obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective N z
  change (mapDomainRingHom R q x).coeff (q b) = 0
  rw [coeff_mapDomainRingHom_apply_sum_fiber]
  calc
    _ = ∑ k : N, x.coeff (k.val * b) :=
      (Fintype.sum_equiv (quotientFiberEquivSubgroup N b) _ _ (fun _ => rfl)).symm
    _ = ∑ _ : N, x.coeff b := by
      apply Finset.sum_congr rfl
      intro k _
      obtain ⟨m, _, hm⟩ := Finset.mem_image.mp
        (mem_zpowers_iff_mem_range_orderOf.mp k.property)
      rw [← hm]
      exact coeff_pow_mul_eq_of_leftInvariant a x hx m b
    _ = 0 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_zpowers, nsmul_eq_mul, hn, zero_mul]

/-- A finite-quotient map that kills a cyclic translation of order zero
in the coefficient ring kills every element invariant under that translation. -/
theorem mapDomainRingHom_eq_zero_of_leftInvariant
    [Finite G] (a : G) [(Subgroup.zpowers a).Normal] (f : G →* H)
    (ha : f a = 1) (x : MonoidAlgebra R G) (hx : of R G a * x = x)
    (hn : (orderOf a : R) = 0) :
    mapDomainRingHom R f x = 0 := by
  have h : Subgroup.zpowers a ≤ f.ker := by
    intro z hz
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
    change f (a ^ n) = 1
    rw [map_zpow, ha, one_zpow]
  let q := QuotientGroup.mk' (Subgroup.zpowers a)
  let g := QuotientGroup.lift (Subgroup.zpowers a) f h
  have hfg : g.comp q = f := MonoidHom.ext fun _ => rfl
  rw [← hfg, mapDomainRingHom_comp, RingHom.comp_apply,
    mapDomainRingHom_quotient_zpowers_eq_zero_of_leftInvariant a x hx hn, map_zero]

end MonoidAlgebra
