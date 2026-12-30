/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Order.Supernatural
public import Mathlib.Data.Fintype.Order

/-!
# Directed lcms and products of supernatural numbers

A finite divisor of a directed lcm already divides one term. This is the
arithmetic reason why a finite supernatural index is detected on one
finite quotient.
-/

@[expose] public section

namespace ProCGroups.Supernatural

noncomputable section

variable {ι : Type*}

/-- The product of an arbitrary family of supernatural numbers is obtained
by summing the exponents over finite subfamilies and taking the supremum. -/
def product (f : ι → Supernatural) : Supernatural :=
  ⨆ s : Finset ι, ∑ i ∈ s, f i

/-- Every finite subproduct divides the product. -/
theorem sum_le_product (f : ι → Supernatural) (s : Finset ι) :
    ∑ i ∈ s, f i ≤ product f :=
  le_iSup (fun t : Finset ι ↦ ∑ i ∈ t, f i) s

/-- For finite families the full finite product attains the supremum. -/
theorem product_eq_sum [Fintype ι] (f : ι → Supernatural) :
    product f = ∑ i, f i := by
  refine le_antisymm (iSup_le fun s ↦ ?_) (sum_le_product f _)
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ ↦ zero_le)

/-- Directed lcms commute with paired multiplication. -/
theorem iSup_add_iSup {f g : ι → Supernatural}
    (hd : ∀ i j, ∃ k, f i ≤ f k ∧ g j ≤ g k) :
    iSup f + iSup g = ⨆ i, f i + g i := by
  funext p
  rw [Pi.add_apply, iSup_apply, iSup_apply, iSup_apply]
  apply ENat.iSup_add_iSup
  intro i j
  obtain ⟨k, hi, hj⟩ := hd i j
  exact ⟨k, add_le_add (hi p) (hj p)⟩

variable [Nonempty ι]

/-- Finite lower bounds on one exponent are witnessed by one member
of any nonempty family. -/
theorem exists_natCast_le_of_le_iSup {f : ι → ℕ∞} {k : ℕ} (h : (k : ℕ∞) ≤ iSup f) :
    ∃ i, (k : ℕ∞) ≤ f i := by
  cases k with
  | zero => exact ⟨Classical.arbitrary ι, zero_le⟩
  | succ k =>
    obtain ⟨i, hi⟩ := lt_iSup_iff.mp
      ((ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self k)).trans_le h)
    refine ⟨i, le_of_not_gt fun he ↦ hi.not_ge ?_⟩
    rw [Nat.cast_succ] at he
    exact (ENat.lt_add_one_iff (ENat.natCast_ne_top k)).mp he

/-- A positive integer divides a directed lcm precisely when it divides
some term. Only its finitely many prime divisors are needed. -/
theorem ofNat_le_iSup_iff {f : ι → Supernatural} (hd : Directed (· ≤ ·) f)
    {m : ℕ} (hm : m ≠ 0) : ofNat m ≤ iSup f ↔ ∃ i, ofNat m ≤ f i := by
  refine ⟨fun h ↦ ?_, fun ⟨i, hi⟩ ↦ hi.trans (le_iSup f i)⟩
  let P := {p : Nat.Primes // p.val ∈ m.factorization.support}
  have : Finite P := Finite.of_injective
    (fun p : P ↦ (⟨p.val.val, p.property⟩ : m.factorization.support))
    (fun _ _ he ↦ Subtype.ext (Subtype.ext
      (congrArg (fun q : m.factorization.support ↦ q.val) he)))
  have hex (p : P) : ∃ i, ofNat m p.val ≤ f i p.val := by
    have hp := h p.val
    rw [ofNat_apply hm, iSup_apply] at hp
    rw [ofNat_apply hm]
    exact exists_natCast_le_of_le_iSup hp
  choose j hj using hex
  obtain ⟨i, hi⟩ := hd.finite_le j
  refine ⟨i, fun p ↦ ?_⟩
  by_cases hpm : p.val ∈ m.factorization.support
  · exact (hj ⟨p, hpm⟩).trans (hi ⟨p, hpm⟩ p)
  · rw [ofNat_apply hm, not_ne_iff.mp (mt Finsupp.mem_support_iff.mpr hpm), Nat.cast_zero]
    exact zero_le

/-- If a directed lcm is finite, it is attained. -/
theorem IsFinite.exists_eq_iSup {f : ι → Supernatural} (h : (iSup f).IsFinite)
    (hd : Directed (· ≤ ·) f) : ∃ i, f i = iSup f := by
  obtain ⟨m, hm, he⟩ := h
  obtain ⟨i, hi⟩ := (ofNat_le_iSup_iff hd hm).mp he.le
  exact ⟨i, le_antisymm (le_iSup f i) (he.ge.trans hi)⟩

end
end ProCGroups.Supernatural
