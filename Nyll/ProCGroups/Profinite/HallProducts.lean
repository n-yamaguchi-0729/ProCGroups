/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Profinite.HallIntersections
public import Nyll.ProCGroups.Profinite.HallComplements

/-!
# Products within a Hall system

A pair of disjoint prime sets gives an exact factorization of the Hall
subgroup corresponding to their union. In particular, the factors
permute as subsets of the ambient group.
-/

@[expose] public section

namespace ProCGroups

open FiniteGroupClass ProC ProC.OpenNormalSubgroup
open scoped Pointwise

variable {G : Type*} [Group G] {H K L : Subgroup G} {σ τ : Set ℕ}

/-- The Hall condition is inherited by intermediate finite groups. -/
theorem IsFiniteHall.subgroupOf [Finite G] (h : IsFiniteHall σ H) (hl : H ≤ L) :
    IsFiniteHall σ (H.subgroupOf L) := by
  refine ⟨?_, h.2.of_dvd (Subgroup.relIndex_dvd_index_of_le hl)⟩
  rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hl).toEquiv]
  exact h.1

/-- Two finite Hall subgroups inside a group supported on the union of
their disjoint prime sets are complementary in that group. -/
theorem IsFiniteHall.isComplement_subgroupOf [Finite G]
    (hH : IsFiniteHall σ H) (hK : IsFiniteHall τ K) (hd : Disjoint σ τ)
    (hL : IsSigmaNumber (σ ∪ τ) (Nat.card L)) (ha : H ≤ L) (hb : K ≤ L) :
    (H.subgroupOf L).IsComplement' (K.subgroupOf L) := by
  have hk := hK.subgroupOf hb
  apply (hH.subgroupOf ha).isComplement
  refine ⟨hk.1.mono (fun _ hp he ↦ Set.disjoint_left.mp hd he hp), ?_⟩
  rw [compl_compl]
  intro p hp hps hpi
  have hpt : p ∉ τ := fun he ↦ hk.2 p hp (fun hn ↦ hn he) hpi
  exact hL p hp (fun he ↦ he.elim hps hpt)
    (dvd_trans hpi (K.subgroupOf L).index_dvd_card)

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G]

/-- Lift a factorization through the finite quotients. No normality or
solvability of the groups is needed. -/
theorem IsProfiniteHall.mul_eq (hH : IsProfiniteHall σ H) (hK : IsProfiniteHall τ K)
    (hd : Disjoint σ τ) (hL : IsProfiniteHall (σ ∪ τ) L) (ha : H ≤ L) (hb : K ≤ L) :
    (H : Set G) * (K : Set G) = (L : Set G) := by
  refine Set.Subset.antisymm ?_ fun g hg ↦ ?_
  · rintro _ ⟨x, hx, y, hy, rfl⟩
    exact L.mul_mem (ha hx) (hb hy)
  apply (mem_closed_iff_forall_openNormal_quotient
    (hH.isClosed.mul_right_of_isCompact hK.isClosed.isCompact)).mpr
  intro U
  let f := (quotientProj U).toMonoidHom
  have hh := (isProfiniteHall_iff hH.isClosed).mp hH U
  have hk := (isProfiniteHall_iff hK.isClosed).mp hK U
  have hl := (isProfiniteHall_iff hL.isClosed).mp hL U
  have hc := hh.isComplement_subgroupOf hk hd hl.1
    (Subgroup.map_mono ha) (Subgroup.map_mono hb)
  obtain ⟨⟨a, b⟩, he⟩ := hc.2 ⟨f g, Subgroup.mem_map_of_mem f hg⟩
  obtain ⟨x, hx, hxa⟩ := (show a.val.val ∈ H.map f from a.property)
  obtain ⟨y, hy, hyb⟩ := (show b.val.val ∈ K.map f from b.property)
  refine ⟨x * y, ⟨x, hx, y, hy, rfl⟩, ?_⟩
  change f (x * y) = f g
  rw [map_mul, hxa, hyb]
  exact congrArg Subtype.val he

/-- Disjoint sets of allowed primes give a product formula for the
intersections of a fixed family of p-complements. -/
theorem hallIntersection_mul {M : Nat.Primes → Subgroup G}
    (h : ∀ p, IsProfiniteHall {p.val}ᶜ (M p)) (hd : Disjoint σ τ) :
    (hallIntersection M σ : Set G) * (hallIntersection M τ : Set G) =
      (hallIntersection M (σ ∪ τ) : Set G) :=
  (isProfiniteHall_hallIntersection h σ).mul_eq (isProfiniteHall_hallIntersection h τ)
    hd (isProfiniteHall_hallIntersection h _) (hallIntersection_mono Set.subset_union_left)
      (hallIntersection_mono Set.subset_union_right)

/-- The Hall subgroup with no allowed prime divisor is trivial. -/
theorem IsProfiniteHall.eq_bot [T2Space G] (h : IsProfiniteHall ∅ H) : H = ⊥ := by
  apply le_antisymm _ bot_le
  intro x hx
  apply Subgroup.mem_bot.mpr
  apply eq_of_forall_quotientProj_eq
  intro U
  have hh := (isProfiniteHall_iff h.isClosed).mp h U
  have hb : H.map (quotientProj U).toMonoidHom = ⊥ := by
    apply Subgroup.card_eq_one.mp
    by_contra hn
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hn
    exact hh.1 p hp (Set.notMem_empty _) hd
  rw [map_one]
  exact Subgroup.mem_bot.mp (hb ▸ Subgroup.mem_map_of_mem _ hx)

end ProCGroups
