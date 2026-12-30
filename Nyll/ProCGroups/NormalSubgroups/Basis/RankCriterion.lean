/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.NormalSubgroups.Basis.NormalClosureRank
public import Nyll.ProCGroups.FreeProC.RankCriteria.GeneratorBounds

/-!
# The exceptional case for the normal-closure rank formula

A singleton first summand leaves the second summand equal to the whole
space. In this case the rank is unchanged. This gives a sharp criterion
for the maximum formula in Ribes–Zalesskii, Theorem 8.1.3.
-/

@[expose] public section

namespace ProCGroups.NormalSubgroups

open FreeProC Generation Presentations Set
open scoped Cardinal

universe u

variable {Z : Type u} [TopologicalSpace Z] {X Y : Set Z} {z : Z}
  {C : FiniteGroupClass.{u}} {F : Type u} [Group F] [TopologicalSpace F]
  [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
  {ι : Z → F} (h : IsPointedCoproduct X Y z)
  (hι : IsEpimorphicallyPointedFreeProCGroupOn (C := C) Z z F ι)

include h hι

/-- If the first summand is the basepoint, the second summand
normally generates the entire group. -/
theorem normalClosure_eq_top_of_subsingleton (hx : X.Subsingleton) :
    closedNormalClosure (range (fun y : Y ↦ ι y)) = ⊤ := by
  have hxy : X ⊆ Y := by
    rw [hx.eq_singleton_of_mem h.left]
    exact singleton_subset_iff.mpr h.right
  have he := (union_eq_self_of_subset_left hxy).symm.trans h.cover
  have hg := hι.generates_range
  rw [TopologicallyGenerates] at hg
  apply top_unique
  rw [← hg]
  apply Subgroup.topologicalClosure_minimal _ _ (closedNormalClosure_isClosed _)
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨w, rfl⟩
  exact subset_closedNormalClosure (range (fun y : Y ↦ ι y))
    ⟨⟨w, he.symm ▸ mem_univ _⟩, rfl⟩

/-- A trivial first summand is harmless exactly for infinite rank.
The full rank formula for proper summands holds in every extension-closed
variety, including all finite groups and all finite `p`-groups. -/
theorem rank_normalClosure_iff [T2Space Z] [CompactSpace Z] [TotallyDisconnectedSpace Z]
    (hC : C.FullFormation) (hy : Y.Nontrivial) {m : Cardinal.{u}}
    (hm : convergentGeneratorRank F = some m) (hpos : 1 < m) :
    convergentGeneratorRank (closedNormalClosure (range (fun y : Y ↦ ι y))) =
      some (max m ℵ₀) ↔ X.Nontrivial ∨ ℵ₀ ≤ m := by
  by_cases hx : X.Nontrivial
  · exact iff_of_true (rank_normalClosure h hι hC hx hy hm hpos) (.inl hx)
  let N := closedNormalClosure (range (fun y : Y ↦ ι y))
  have he : N = ⊤ := normalClosure_eq_top_of_subsingleton h hι (Set.not_nontrivial_iff.mp hx)
  have hs : Function.Surjective N.subtype :=
    fun x ↦ ⟨⟨x, he.symm ▸ Subgroup.mem_top x⟩, rfl⟩
  let e := ContinuousMulEquiv.ofBijectiveCompactToT2 N.subtype continuous_subtypeVal
    ⟨N.subtype_injective, hs⟩
  obtain ⟨_, _, hn⟩ := exists_generators_convergentGeneratorRank (G := N)
  have hl := Characterization.convergentGeneratorRank_le_of_surjective
    (⟨e.symm.toMonoidHom, e.symm.continuous⟩ : F →ₜ* N) e.symm.surjective
  have hu := Characterization.convergentGeneratorRank_le_of_surjective
    (ContinuousMonoidHom.subtype N) hs
  rw [hn, hm, Option.some_le_some] at hl hu
  rw [hn, le_antisymm hl hu, Option.some_inj, or_iff_right hx, eq_comm, max_eq_left_iff]

end ProCGroups.NormalSubgroups
