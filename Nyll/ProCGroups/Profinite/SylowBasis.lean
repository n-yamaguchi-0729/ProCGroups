/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Profinite.HallProducts
public import Nyll.ProCGroups.Profinite.ProsolvableHall
public import Mathlib.Data.Finset.Sort

/-!
# Sylow bases of profinite groups

Choose a p-complement for every prime. Their intersections produce
pairwise permuting Sylow subgroups. Even products taken in increasing
prime order are dense in the group.
-/

@[expose] public section

namespace ProCGroups

open FiniteGroupClass ProC ProC.OpenNormalSubgroup
open scoped Pointwise

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-- A choice of one Sylow subgroup for every prime, with each pair
permuting as subsets of the group. -/
structure IsProfiniteSylowBasis (S : Nat.Primes → Subgroup G) : Prop where
  /-- The subgroup at each prime is Sylow. -/
  sylow : ∀ p, IsProfiniteSylow p.val (S p)
  /-- The two possible orders give the same product set. -/
  permute : ∀ p q, (S p : Set G) * (S q : Set G) = (S q : Set G) * (S p : Set G)

variable {M : Nat.Primes → Subgroup G}
  (h : ∀ p, IsProfiniteHall {p.val}ᶜ (M p))

include h

/-- **Ribes–Zalesskii, Proposition 2.3.9(a,b).** Intersecting all chosen
p-complements except the one at q gives the q-member of a Sylow basis. -/
theorem isProfiniteSylowBasis_hallIntersection :
    IsProfiniteSylowBasis (fun q ↦ hallIntersection M {q.val}) where
  sylow q := isProfiniteHall_hallIntersection h {q.val}
  permute p q := by
    by_cases he : p = q
    · subst q
      rfl
    have hd : Disjoint ({p.val} : Set ℕ) {q.val} :=
      Set.disjoint_singleton.mpr fun hp ↦ he (Subtype.ext hp)
    rw [hallIntersection_mul h hd, hallIntersection_mul h hd.symm, Set.union_comm]

variable [T2Space G]

/-- A product of distinct Sylow factors, in any specified order, is the
Hall subgroup for that finite set of primes. -/
theorem prod_hallIntersection (l : List Nat.Primes) (hl : l.Nodup) :
    (l.map fun p ↦ (hallIntersection M {p.val} : Set G)).prod =
      (hallIntersection M ((fun p : Nat.Primes ↦ p.val) '' {p | p ∈ l}) : Set G) := by
  induction l with
  | nil =>
    have he : (fun p : Nat.Primes ↦ p.val) '' {p | p ∈ ([] : List Nat.Primes)} =
        (∅ : Set ℕ) :=
      by simp only [List.not_mem_nil, Set.ofPred_false, Set.image_empty]
    rw [he, (isProfiniteHall_hallIntersection h ∅).eq_bot]
    rfl
  | cons p l ih =>
    obtain ⟨hp, hl⟩ := List.nodup_cons.mp hl
    have hd : Disjoint ({p.val} : Set ℕ)
        ((fun p : Nat.Primes ↦ p.val) '' {q | q ∈ l}) := by
      apply Set.disjoint_left.mpr
      rintro _ rfl ⟨q, hq, he⟩
      exact hp ((Subtype.ext he : q = p) ▸ hq)
    rw [List.map_cons, List.prod_cons, ih hl, hallIntersection_mul h hd]
    have hs : {q : Nat.Primes | q ∈ p :: l} = insert p {q | q ∈ l} := by
      ext
      exact List.mem_cons
    rw [hs, Set.image_insert_eq, Set.singleton_union]

/-- **Ribes–Zalesskii, Proposition 2.3.9(a).** Ordered finite products
of the Sylow factors are dense. Thus the order of the factors in this
density statement can be fixed in advance. -/
theorem dense_ordered_sylow_products :
    Dense {g : G | ∃ l : List Nat.Primes, l.Pairwise (fun p q ↦ p.val < q.val) ∧
      g ∈ (l.map fun p ↦ (hallIntersection M {p.val} : Set G)).prod} := by
  intro x
  apply (mem_closed_iff_forall_openNormal_quotient isClosed_closure).mpr
  intro U
  let Q := G ⧸ (U : Subgroup G)
  let : LinearOrder Nat.Primes := inferInstanceAs (LinearOrder {p : ℕ // p.Prime})
  let s : Finset Nat.Primes := (Nat.card Q).primeFactors.subtype Nat.Prime
  let l := s.sort
  have hl : l.SortedLT := Finset.sortedLT_sort _
  let σ := (fun p : Nat.Primes ↦ p.val) '' {p | p ∈ l}
  have hs : IsSigmaNumber σ (Nat.card Q) := by
    intro p hp hn hd
    refine hn ⟨⟨p, hp⟩, ?_, rfl⟩
    exact (Finset.mem_sort _).mpr (Finset.mem_subtype.mpr
      (Nat.mem_primeFactors.mpr ⟨hp, hd, Nat.card_pos.ne'⟩))
  let H := hallIntersection M σ
  have htop : H.map (quotientProj U).toMonoidHom = ⊤ := by
    apply Subgroup.index_eq_one.mp
    have hi := (isProfiniteHall_hallIntersection h σ).index U
    exact Nat.eq_one_of_dvd_coprimes (hs.coprime_compl hi)
      (Subgroup.index_dvd_card _) (dvd_refl _)
  obtain ⟨g, hg, he⟩ := (show quotientProj U x ∈ H.map (quotientProj U).toMonoidHom from
    htop.symm ▸ Subgroup.mem_top _)
  refine ⟨g, subset_closure ⟨l, hl.pairwise, ?_⟩, he⟩
  rw [prod_hallIntersection h l hl.nodup]
  exact hg

omit h in
/-- Every prosolvable group has a Sylow basis. -/
theorem exists_profiniteSylowBasis (hs : HasOpenNormalBasisInClass solvable G) :
    ∃ S : Nat.Primes → Subgroup G, IsProfiniteSylowBasis S := by
  choose M hM using fun p : Nat.Primes ↦
    (hasProfiniteHallTheory_of_prosolvable {p.val}ᶜ hs).exists_hall
  exact ⟨_, isProfiniteSylowBasis_hallIntersection hM⟩

end ProCGroups
