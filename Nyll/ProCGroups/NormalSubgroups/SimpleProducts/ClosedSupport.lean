/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.NormalSubgroups.SimpleProducts.CoordinateFactors

/-!
# Support of a closed normal subgroup

If every nontrivial projection of a closed normal subgroup is to a
nonabelian simple factor, the subgroup is exactly the product on those
indices. Closedness is used to pass from finite support to arbitrary
tuples.
-/

@[expose] public section

namespace ProCGroups.NormalSubgroups.SimpleProduct

variable {ι : Type*} {S : ι → Type*} [∀ i, Group (S i)] {K : Subgroup (∀ i, S i)}

/-- If all single-coordinate truncations of x belong to K, every finite
set of coordinates of x is realized by an element of K. -/
theorem finite_restriction_mem [DecidableEq ι] {x : ∀ i, S i}
    (hx : ∀ i, Pi.mulSingle i (x i) ∈ K) (t : Finset ι) :
    (fun i ↦ if i ∈ t then x i else 1) ∈ K := by
  induction t using Finset.induction_on with
  | empty =>
    have he : (fun i ↦ if i ∈ (∅ : Finset ι) then x i else 1) = 1 :=
      funext fun i ↦ ite_eq_right (Finset.notMem_empty i)
    rw [he]
    exact K.one_mem
  | @insert i t hi ht =>
    have he : (fun j ↦ if j ∈ insert i t then x j else 1) =
        Pi.mulSingle i (x i) * (fun j ↦ if j ∈ t then x j else 1) := by
      funext j
      rw [Pi.mul_apply]
      by_cases hji : j = i
      · subst j
        rw [ite_eq_left (Finset.mem_insert_self _ _), ite_eq_right hi,
          Pi.mulSingle_eq_same, mul_one]
      · simp only [Pi.mulSingle_eq_of_ne hji, one_mul, Finset.mem_insert, or_iff_right hji]
    rw [he]
    exact K.mul_mem (hx i) ht

variable [∀ i, TopologicalSpace (S i)] [∀ i, T1Space (S i)] [∀ i, CompactSpace (S i)]

/-- Membership of single-coordinate truncations suffices for a closed subgroup. -/
theorem mem_of_mulSingle_mem [DecidableEq ι] (hc : IsClosed (K : Set (∀ i, S i)))
    {x : ∀ i, S i} (hx : ∀ i, Pi.mulSingle i (x i) ∈ K) : x ∈ K := by
  let F (i : ι) : Set (∀ j, S j) := {y | y i = x i}
  have hf (i : ι) : IsClosed (F i) := isClosed_singleton.preimage (continuous_apply i)
  have hn (t : Finset ι) : ((K : Set (∀ i, S i)) ∩ ⋂ i ∈ t, F i).Nonempty :=
    ⟨_, finite_restriction_mem hx t, Set.mem_iInter₂.mpr fun _ hi ↦ ite_eq_left hi⟩
  obtain ⟨y, hy, he⟩ := hc.isCompact.inter_iInter_nonempty F hf hn
  have : y = x := funext fun i ↦ Set.mem_iInter.mp he i
  exact this ▸ hy

variable [K.Normal] [∀ i, IsSimpleGroup (S i)]

/-- A closed normal subgroup contains every element supported on its
active nonabelian coordinates. -/
theorem supported_le_of_noncommutative {t : Set ι}
    (hc : IsClosed (K : Set (∀ i, S i))) (ht : t ⊆ active K)
    (hn : ∀ i ∈ t, IsNoncommutativeGroup (S i)) : supported S t ≤ K := by
  classical
  intro x hx
  apply mem_of_mulSingle_mem hc
  intro i
  by_cases hi : i ∈ t
  · exact (mulSingle_mem_iff (hn i hi)).mpr (ht hi) (x i)
  · rw [mem_supported.mp hx i hi, Pi.mulSingle_one]
    exact K.one_mem

/-- **Ribes–Zalesskii, Lemma 8.2.4(b).** Every closed normal subgroup
of a product of nonabelian simple groups is a coordinate subproduct. -/
theorem eq_supported_active (hc : IsClosed (K : Set (∀ i, S i)))
    (hn : ∀ i ∈ active K, IsNoncommutativeGroup (S i)) :
    K = supported S (active K) := by
  refine le_antisymm ?_ (supported_le_of_noncommutative hc Set.Subset.rfl hn)
  exact fun _ hx ↦ mem_supported.mpr fun _ hi ↦ eq_one_of_not_active hi hx

end ProCGroups.NormalSubgroups.SimpleProduct
