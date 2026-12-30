/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.RingTheory.PowerSeries.VariableReduction
public import Mathlib.RingTheory.MvPowerSeries.Order

/-!
# Lowest-degree terms under nonlinear substitutions

Only the linear parts of substituted variables contribute in the first nonzero total degree.
This gives the actual nonlinear comparison required by the Fox action, rather than assuming
that the action is a rescaling.
-/

@[expose] public section

namespace MvPowerSeries

open scoped BigOperators

variable {σ R : Type*} [CommRing R]

/-- The degree-zero homogeneous component is the original constant coefficient. -/
theorem homogeneousComponent_zero_eq_C (f : MvPowerSeries σ R) :
    homogeneousComponent 0 f = C (constantCoeff f) := by
  classical
  ext d
  rw [coeff_homogeneousComponent, coeff_C]
  by_cases hd : d = 0
  · subst d
    simp only [map_zero, coeff_zero_eq_constantCoeff_apply]
  · rw [ite_eq_right hd, ite_eq_right (fun h => hd ((Finsupp.degree_eq_zero_iff d).mp h))]

private theorem homogeneousComponent_one_X (i : σ) :
    homogeneousComponent 1 (X i : MvPowerSeries σ R) = X i := by
  classical
  ext d
  rw [coeff_homogeneousComponent, coeff_X]
  by_cases hd : d = Finsupp.single i 1
  · subst d
    simp only [Finsupp.degree_single, ite_true]
  · rw [ite_eq_right hd]
    exact ite_self _

private theorem lowest_pow (f : MvPowerSeries σ R) (hf : constantCoeff f = 0) (n : ℕ) :
    homogeneousComponent n (f ^ n) = (homogeneousComponent 1 f) ^ n := by
  induction n with
  | zero =>
      rw [pow_zero, pow_zero, homogeneousComponent_zero_eq_C, map_one, map_one]
  | succ n ih =>
      rw [pow_succ, homogeneousComponent_mul_of_le_order
        (le_order_pow_of_constantCoeff_eq_zero n hf)
        (one_le_order_iff_constCoeff_eq_zero.mpr hf), ih, pow_succ]

private theorem product_order_bound {ι : Type*} (s : Finset ι) (k : ι → ℕ)
    (a : ι → MvPowerSeries σ R) (ha : ∀ i, constantCoeff (a i) = 0) :
    (∑ i ∈ s, k i : ℕ) ≤ order (∏ i ∈ s, a i ^ k i) := by
  refine le_trans ?_ (le_order_prod (fun i => a i ^ k i) s)
  exact_mod_cast Finset.sum_le_sum (fun i _ =>
    le_order_pow_of_constantCoeff_eq_zero (k i) (ha i))

private theorem lowest_product {ι : Type*} (s : Finset ι) (k : ι → ℕ)
    (a : ι → MvPowerSeries σ R) (ha : ∀ i, constantCoeff (a i) = 0) :
    homogeneousComponent (∑ i ∈ s, k i) (∏ i ∈ s, a i ^ k i) =
      ∏ i ∈ s, (homogeneousComponent 1 (a i)) ^ k i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty, Finset.prod_empty, homogeneousComponent_zero_eq_C,
        map_one]
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi, Finset.prod_insert hi,
        homogeneousComponent_mul_of_le_order
          (le_order_pow_of_constantCoeff_eq_zero (k i) (ha i))
          (product_order_bound s k a ha), lowest_pow, ih]
      exact ha i

/-- Substitutions with the same linear part agree on the first possible nonzero degree. -/
theorem coeff_subst_eq_of_linearPart_eq
    (a b : σ → MvPowerSeries σ R) (ha : HasSubst a) (hb : HasSubst b)
    (ha₀ : ∀ i, constantCoeff (a i) = 0) (hb₀ : ∀ i, constantCoeff (b i) = 0)
    (hab : ∀ i, homogeneousComponent 1 (a i) = homogeneousComponent 1 (b i))
    (f : MvPowerSeries σ R) (d : σ →₀ ℕ) (hf : d.degree ≤ f.order) :
    coeff d (subst a f) = coeff d (subst b f) := by
  classical
  rw [coeff_subst ha, coeff_subst hb]
  apply finsum_congr
  intro e
  by_cases he : e.degree < d.degree
  · have hz : coeff e f = 0 :=
      coeff_of_lt_order ((ENat.natCast_lt_natCast.mpr he).trans_le hf)
    rw [hz, zero_smul, zero_smul]
  · by_cases hed : e.degree = d.degree
    · have hp : homogeneousComponent d.degree (e.prod fun i k => a i ^ k) =
          homogeneousComponent d.degree (e.prod fun i k => b i ^ k) := by
        rw [← hed]
        change homogeneousComponent (∑ i ∈ e.support, e i) (∏ i ∈ e.support, a i ^ e i) =
          homogeneousComponent (∑ i ∈ e.support, e i) (∏ i ∈ e.support, b i ^ e i)
        rw [lowest_product e.support e a ha₀, lowest_product e.support e b hb₀]
        exact Finset.prod_congr rfl (fun i _ => congrArg (· ^ e i) (hab i))
      have hc := congrArg (coeff d) hp
      simp only [coeff_homogeneousComponent, ite_true] at hc
      rw [hc]
    · have hde : d.degree < e.degree := lt_of_le_of_ne (Nat.le_of_not_gt he) (Ne.symm hed)
      have hz (c : σ → MvPowerSeries σ R) (hc : ∀ i, constantCoeff (c i) = 0) :
          coeff d (e.prod fun i k => c i ^ k) = 0 := by
        apply coeff_of_lt_order
        refine (ENat.natCast_lt_natCast.mpr hde).trans_le ?_
        simpa only [Finsupp.degree_apply, Finsupp.prod] using
          product_order_bound e.support e c hc
      rw [hz a ha₀, hz b hb₀, smul_zero]

/-- A nonlinear substitution with scalar linear part has the expected lowest-degree weight. -/
theorem coeff_subst_diagonal_of_le_order
    (a : σ → MvPowerSeries σ R) (ha : HasSubst a)
    (ha₀ : ∀ i, constantCoeff (a i) = 0) (q : R)
    (ha₁ : ∀ i, homogeneousComponent 1 (a i) = q • X i)
    (f : MvPowerSeries σ R) (d : σ →₀ ℕ) (hf : d.degree ≤ f.order) :
    coeff d (subst a f) = q ^ d.degree * coeff d f := by
  let b : σ → MvPowerSeries σ R := fun i => q • X i
  have hb : HasSubst b := HasSubst.smul_X (fun _ : σ => q)
  have hb₀ (i : σ) : constantCoeff (b i) = 0 := by
    change constantCoeff (q • (X i : MvPowerSeries σ R)) = 0
    rw [constantCoeff_smul, constantCoeff_X, smul_zero]
  have hab (i : σ) : homogeneousComponent 1 (a i) = homogeneousComponent 1 (b i) := by
    change homogeneousComponent 1 (a i) = homogeneousComponent 1 (q • X i)
    rw [ha₁, map_smul, homogeneousComponent_one_X]
  have hlinear : rescale (fun _ : σ => q) f = subst b f :=
    rescale_eq_subst (fun _ : σ => q) f
  calc
    coeff d (subst a f) = coeff d (subst b f) :=
      coeff_subst_eq_of_linearPart_eq a b ha hb ha₀ hb₀ hab f d hf
    _ = coeff d (rescale (fun _ : σ => q) f) := congrArg (coeff d) hlinear.symm
    _ = q ^ d.degree * coeff d f := coeff_rescale_const q d f

/-- Zero-constant substitutions do not lower total order. -/
theorem order_le_subst_of_constantCoeff_zero
    (a : σ → MvPowerSeries σ R) (ha : HasSubst a)
    (ha₀ : ∀ i, constantCoeff (a i) = 0) (f : MvPowerSeries σ R) :
    f.order ≤ (subst a f).order := by
  have h₁ : (1 : ℕ∞) ≤ ⨅ i, (a i).order :=
    le_iInf (fun i => one_le_order_iff_constCoeff_eq_zero.mpr (ha₀ i))
  calc
    f.order = 1 * f.order := (one_mul _).symm
    _ ≤ (⨅ i, (a i).order) * f.order := mul_le_mul_left h₁ _
    _ ≤ (subst a f).order := le_order_subst ha f

/-- Multiplication by a series only uses its constant coefficient in the lowest degree. -/
theorem coeff_mul_of_degree_le_order (f g : MvPowerSeries σ R) (d : σ →₀ ℕ)
    (hf : d.degree ≤ f.order) :
    coeff d (f * g) = coeff d f * constantCoeff g := by
  have h := congrArg (coeff d)
    (homogeneousComponent_mul_of_le_order hf (show (0 : ℕ∞) ≤ g.order from bot_le))
  simp only [Nat.add_zero, homogeneousComponent_zero_eq_C, coeff_mul_C,
    coeff_homogeneousComponent, ite_true] at h
  exact h

/-- Infinite-order scalar linear part forces every fixed series with zero constant term
under the actual nonlinear substitution to vanish. -/
theorem eq_zero_of_subst_eq_of_constantCoeff_zero [IsDomain R]
    (a : σ → MvPowerSeries σ R) (ha : HasSubst a)
    (ha₀ : ∀ i, constantCoeff (a i) = 0)
    (q : Rˣ) (hq : ¬ IsOfFinOrder q)
    (ha₁ : ∀ i, homogeneousComponent 1 (a i) = (q : R) • X i)
    (f : MvPowerSeries σ R) (hf₀ : constantCoeff f = 0) (hf : subst a f = f) :
    f = 0 := by
  classical
  by_contra hne
  obtain ⟨d, hd, horder⟩ := exists_coeff_ne_zero_and_order
    (ne_zero_iff_order_finite.mp hne)
  have hdpos : 0 < d.degree := by
    by_contra h
    have hd0 : d = 0 := (Finsupp.degree_eq_zero_iff d).mp (Nat.eq_zero_of_not_pos h)
    subst d
    exact hd ((coeff_zero_eq_constantCoeff_apply f).trans hf₀)
  have hqpow : (q : R) ^ d.degree ≠ 1 := by
    intro h
    apply hq
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨d.degree, hdpos, Units.ext h⟩
  have hc := congrArg (coeff d) hf
  rw [coeff_subst_diagonal_of_le_order a ha ha₀ (q : R) ha₁ f d horder.le] at hc
  have hz : ((q : R) ^ d.degree - 1) * coeff d f = 0 := by
    rw [sub_mul, one_mul, hc, sub_self]
  exact hd ((mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hqpow))

/-- The constants are the only fixed series for an actual nonlinear substitution whose
scalar linear part has infinite order. -/
theorem eq_constant_of_subst_eq [IsDomain R]
    (a : σ → MvPowerSeries σ R) (ha : HasSubst a)
    (ha₀ : ∀ i, constantCoeff (a i) = 0)
    (q : Rˣ) (hq : ¬ IsOfFinOrder q)
    (ha₁ : ∀ i, homogeneousComponent 1 (a i) = (q : R) • X i)
    (f : MvPowerSeries σ R) (hf : subst a f = f) : f = C (constantCoeff f) := by
  apply sub_eq_zero.mp
  apply eq_zero_of_subst_eq_of_constantCoeff_zero a ha ha₀ q hq ha₁
  · rw [map_sub, constantCoeff_C, sub_self]
  · rw [subst_sub ha, hf, subst_C]

/-- The first nonzero degree of a Fox-shaped semilinear matrix action has weight q^(n+1). -/
theorem coeff_semilinear_matrix_action_of_le_order
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : σ → MvPowerSeries σ R) (ha : HasSubst a)
    (ha₀ : ∀ i, constantCoeff (a i) = 0) (q : R)
    (ha₁ : ∀ i, homogeneousComponent 1 (a i) = q • X i)
    (m : ι → ι → MvPowerSeries σ R)
    (hm : ∀ i j, constantCoeff (m i j) = if i = j then q else 0)
    (v : ι → MvPowerSeries σ R) (d : σ →₀ ℕ)
    (hv : ∀ i, d.degree ≤ (v i).order) (j : ι) :
    coeff d (∑ i, subst a (v i) * m i j) = q ^ (d.degree + 1) * coeff d (v j) := by
  rw [map_sum]
  have hterm (i : ι) : coeff d (subst a (v i) * m i j) =
      (q ^ d.degree * coeff d (v i)) * (if i = j then q else 0) := by
    rw [coeff_mul_of_degree_le_order _ _ d
      ((hv i).trans (order_le_subst_of_constantCoeff_zero a ha ha₀ (v i))),
      coeff_subst_diagonal_of_le_order a ha ha₀ q ha₁ _ d (hv i), hm]
  simp only [hterm]
  rw [Finset.sum_eq_single j]
  · rw [ite_eq_left rfl, pow_succ]
    ring
  · intro i _ hij
    rw [ite_eq_right hij, mul_zero]
  · intro hj
    exact False.elim (hj (Finset.mem_univ j))

/-- A Fox-shaped semilinear action has no positive-degree eigenvector of eigenvalue q
when its substitution and constant matrix both have scalar q of infinite order. -/
theorem vector_eq_zero_of_semilinear_eigen_eq [IsDomain R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : σ → MvPowerSeries σ R) (ha : HasSubst a)
    (ha₀ : ∀ i, constantCoeff (a i) = 0)
    (q : Rˣ) (hq : ¬ IsOfFinOrder q)
    (ha₁ : ∀ i, homogeneousComponent 1 (a i) = (q : R) • X i)
    (m : ι → ι → MvPowerSeries σ R)
    (hm : ∀ i j, constantCoeff (m i j) = if i = j then (q : R) else 0)
    (v : ι → MvPowerSeries σ R) (hv₀ : ∀ i, constantCoeff (v i) = 0)
    (hv : ∀ j, ∑ i, subst a (v i) * m i j = (q : R) • v j) :
    v = 0 := by
  have hcoeff : ∀ n : ℕ, ∀ d : σ →₀ ℕ, d.degree = n → ∀ j, coeff d (v j) = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro d hd j
      by_cases hn : n = 0
      · have hd₀ : d = 0 := (Finsupp.degree_eq_zero_iff d).mp (hd.trans hn)
        rw [hd₀, coeff_zero_eq_constantCoeff_apply, hv₀]
      · have horder (i : ι) : d.degree ≤ (v i).order := by
          apply nat_le_order
          intro e he
          exact ih e.degree (he.trans_eq hd) e rfl i
        have hc := congrArg (coeff d) (hv j)
        rw [coeff_semilinear_matrix_action_of_le_order a ha ha₀ (q : R) ha₁
          m hm v d horder j, coeff_smul] at hc
        have hqpow : (q : R) ^ d.degree ≠ 1 := by
          intro heq
          apply hq
          refine isOfFinOrder_iff_pow_eq_one.mpr ⟨d.degree, ?_, Units.ext heq⟩
          rw [hd]
          exact Nat.pos_of_ne_zero hn
        have hz : (q : R) * ((q : R) ^ d.degree - 1) * coeff d (v j) = 0 := by
          calc
            _ = (q : R) ^ (d.degree + 1) * coeff d (v j) -
                (q : R) * coeff d (v j) := by rw [pow_succ]; ring
            _ = 0 := sub_eq_zero.mpr hc
        exact (mul_eq_zero.mp hz).resolve_left
          (mul_ne_zero q.ne_zero (sub_ne_zero.mpr hqpow))
  funext j
  ext d
  exact hcoeff d.degree d rfl j

end MvPowerSeries
