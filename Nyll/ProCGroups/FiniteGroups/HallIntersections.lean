/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGroups.Hall
public import Nyll.ProCGroups.FiniteGroups.SigmaMonotonicity

/-!
# Intersecting Hall subgroups with coprime indices

Pairwise coprimality of the indices yields a Hall subgroup by intersection,
even with infinitely many, possibly repeated, constraints. These intersections
commute with surjections.
-/

@[expose] public section

namespace ProCGroups

open FiniteGroupClass

variable {G : Type*} [Group G] [Finite G] {I : Type*}
  {σ : I → Set ℕ} {H : I → Subgroup G}

/-- Two subgroups with coprime indices have intersection of index the product. -/
theorem index_inf_of_coprime {A B : Subgroup G} (h : A.index.Coprime B.index) :
    (A ⊓ B).index = A.index * B.index := by
  exact le_antisymm Subgroup.index_inf_le
    (Nat.le_of_dvd (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite)
      (h.mul_dvd_of_dvd_of_dvd (Subgroup.index_dvd_of_le inf_le_left)
        (Subgroup.index_dvd_of_le inf_le_right)))

/-- An arbitrary intersection in a finite group is already a finite intersection. -/
theorem exists_finset_iInf_subgroup (H : I → Subgroup G) :
    ∃ s : Finset I, (⨅ i ∈ s, H i) = ⨅ i, H i := by
  classical
  let X := {x : G // x ∉ ⨅ i, H i}
  have hex (x : X) : ∃ i, x.val ∉ H i :=
    not_forall.mp (fun h ↦ x.property (Subgroup.mem_iInf.mpr h))
  choose f hf using hex
  let s := (Set.finite_range f).toFinset
  refine ⟨s, le_antisymm ?_ (le_iInf fun i ↦ le_iInf fun _ ↦ iInf_le H i)⟩
  intro x hx
  by_contra hn
  let y : X := ⟨x, hn⟩
  have hy : f y ∈ s := (Set.Finite.mem_toFinset _).mpr ⟨y, rfl⟩
  exact hf y (Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp hx (f y)) hy)

/-- The intersection of Hall subgroups with pairwise disjoint sets of
excluded primes is Hall for the common set of allowed primes. -/
theorem isFiniteHall_iInf (h : ∀ i, IsFiniteHall (σ i) (H i))
    (hd : Pairwise fun i j ↦ Disjoint (σ i)ᶜ (σ j)ᶜ) :
    IsFiniteHall (⋂ i, σ i) (⨅ i, H i) := by
  classical
  constructor
  · intro p hp hn hv
    exact hn (Set.mem_iInter.mpr fun i ↦ by
      by_contra hi
      exact (h i).1 p hp hi (dvd_trans hv (Subgroup.card_dvd_of_le (iInf_le H i))))
  · obtain ⟨s, hs⟩ := exists_finset_iInf_subgroup H
    rw [← hs]
    let T (s : Finset I) := {p : ℕ | ∃ i ∈ s, p ∉ σ i}
    suffices IsSigmaNumber (T s) (⨅ i ∈ s, H i).index by
      refine this.mono ?_
      rintro p ⟨i, _, hi⟩ hx
      exact hi (Set.mem_iInter.mp hx i)
    clear hs
    induction s using Finset.induction_on with
    | empty =>
      rw [show (⨅ i ∈ (∅ : Finset I), H i) = ⊤ by
        simp only [Finset.notMem_empty, iInf_of_empty, iInf_top], Subgroup.index_top]
      exact fun p hp _ hv ↦ hp.ne_one (Nat.dvd_one.mp hv)
    | @insert i s hi ih =>
      have hc : (H i).index.Coprime (⨅ j ∈ s, H j).index := by
        apply (h i).2.coprime_compl
        refine ih.mono ?_
        rintro p ⟨j, hj, he⟩ hpi
        exact Set.disjoint_left.mp (hd (show i ≠ j from fun h ↦ hi (h.symm ▸ hj))) hpi he
      rw [Finset.iInf_insert, index_inf_of_coprime hc]
      refine IsSigmaNumber.mul ((h i).2.mono ?_) (ih.mono ?_)
      · exact fun p hp ↦ ⟨i, Finset.mem_insert_self _ _, hp⟩
      · rintro p ⟨j, hj, he⟩
        exact ⟨j, Finset.mem_insert_of_mem hj, he⟩

/-- For Hall subgroups with coprime indices, image commutes with the
intersection under any surjective homomorphism. -/
theorem map_iInf_hall {L : Type*} [Group L] [Finite L] (f : G →* L)
    (hf : Function.Surjective f) (h : ∀ i, IsFiniteHall (σ i) (H i))
    (hd : Pairwise fun i j ↦ Disjoint (σ i)ᶜ (σ j)ᶜ) :
    (⨅ i, H i).map f = ⨅ i, (H i).map f :=
  ((isFiniteHall_iInf h hd).map f hf).eq_of_le
    (isFiniteHall_iInf (fun i ↦ (h i).map f hf) hd).1
    (le_iInf fun i ↦ Subgroup.map_mono (iInf_le H i))

end ProCGroups
