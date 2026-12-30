/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.NormalSubgroups.Basis.RankFromConjugates

/-!
# Rank of the normal closure of a proper summand

The first summand must have a non-basepoint letter for the infinite
orbit argument. If it is just the basepoint, the normal closure is
the entire free group and its rank can be finite.
-/

@[expose] public section

namespace ProCGroups.NormalSubgroups

open FiniteGroupClass FreeProC ProC Generation Presentations Set

universe u

variable {Z : Type u} [TopologicalSpace Z] {X Y : Set Z} {z : Z}
  {C : FiniteGroupClass.{u}} {F G : Type u} [Group F] [TopologicalSpace F]
  [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [TotallyDisconnectedSpace G] {ι : Z → F} {a : X → G}
  (h : IsPointedCoproduct X Y z)
  (hι : IsEpimorphicallyPointedFreeProCGroupOn (C := C) Z z F ι)
  (ha : IsEpimorphicallyPointedFreeProCGroupOn (C := C) X ⟨z, h.left⟩ G a)


open scoped Cardinal

variable [T2Space Z] [CompactSpace Z] [TotallyDisconnectedSpace Z]

include hι in
/-- A non-basepoint letter in the second summand ensures a nontrivial
normal closure. -/
theorem nontrivial_normalClosure [Nontrivial F] (hC : C.Formation) (hy : Y.Nontrivial)
    (hz : z ∈ Y) : Nontrivial (closedNormalClosure (range (fun y : Y ↦ ι y))) := by
  have : Nontrivial Y := nontrivial_coe_sort.mpr hy
  obtain ⟨y, hy'⟩ := exists_ne (⟨z, hz⟩ : Y)
  exact (Subgroup.nontrivial_iff_exists_ne_one _).mpr
    ⟨ι y, subset_closedNormalClosure (range (fun w : Y ↦ ι w)) ⟨y, rfl⟩,
      fun he ↦ hy' (Subtype.ext (hι.injective hC (he.trans hι.map_base.symm)))⟩

include hι ha in
/-- **Ribes–Zalesskii, Theorem 8.1.3, rank.** With both summands
nontrivial the rank of the normal closure is the larger of the
countable cardinal and the convergent generator rank of the full group. -/
theorem rank_normalClosure_of_marked [Nontrivial F] (hC : C.MelnikovFormation)
    {s : G →ₜ* F} (hs : ∀ x : X, s (a x) = ι x) (hx : X.Nontrivial) (hy : Y.Nontrivial)
    {m : Cardinal.{u}} (hm : convergentGeneratorRank F = some m) :
    convergentGeneratorRank (closedNormalClosure (range (fun y : Y ↦ ι y))) =
      some (max m ℵ₀) := by
  have : CompactSpace X := h.isClosed_left.isClosedEmbedding_subtypeVal.compactSpace
  have : CompactSpace Y := h.symm.isClosed_left.isClosedEmbedding_subtypeVal.compactSpace
  have : Nontrivial X := nontrivial_coe_sort.mpr hx
  have : Nontrivial Y := nontrivial_coe_sort.mpr hy
  obtain ⟨x, hx'⟩ := exists_ne (⟨z, h.left⟩ : X)
  obtain ⟨y, hy'⟩ := exists_ne (⟨z, h.right⟩ : Y)
  have : Nontrivial G := by
    refine ⟨a x, 1, fun he ↦ hx' (Subtype.ext (hι.injective hC.formation ?_))⟩
    exact (hs x).symm.trans ((congrArg s (he.trans ha.map_base.symm)).trans (hs ⟨z, h.left⟩))
  have := infinite_of_pointed_basis hC ha hx'
  have := nontrivial_normalClosure hι hC.formation hy h.right
  obtain ⟨q, _⟩ := exists_summandEquiv h hι ha hC.formation
  exact rank_of_collapsedProduct hC.formation _ q
    (pointedFree_conjugateLetter h hι ha s hC hs) hy' hm

include h hι in
/-- For extension-closed varieties the rank formula of the theorem
depends only on the original basis, the partition and the rank. -/
theorem rank_normalClosure (hC : C.FullFormation) (hx : X.Nontrivial) (hy : Y.Nontrivial)
    {m : Cardinal.{u}} (hm : convergentGeneratorRank F = some m) (hpos : 1 < m) :
    convergentGeneratorRank (closedNormalClosure (range (fun y : Y ↦ ι y))) =
      some (max m ℵ₀) := by
  have : Nontrivial F := by
    by_contra hn
    have := not_nontrivial_iff_subsingleton.mp hn
    have hg : TopologicallyGenerates (∅ : Set F) :=
      top_unique fun x _ ↦ (Subsingleton.elim (1 : F) x) ▸ Subgroup.one_mem _
    have hle := convergentGeneratorRank_le_mk hm ⟨hg, ConvergesToOne.of_finite finite_empty⟩
    rw [Cardinal.mk_eq_zero_iff.mpr inferInstance] at hle
    exact hpos.not_ge (hle.trans zero_le_one)
  have hX := Space.pointedFree hC.melnikovFormation.formation (⟨z, h.left⟩ : X)
  obtain ⟨_, hs, _⟩ := pointedFree_normalClosure h hι hX hC
  exact rank_normalClosure_of_marked h hι hX hC.melnikovFormation hs hx hy hm

end ProCGroups.NormalSubgroups
