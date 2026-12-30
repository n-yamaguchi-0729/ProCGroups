/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.StrongCompleteness.Abelian
public import Nyll.ProCGroups.StrongCompleteness.AbstractHallImages
public import Nyll.ProCGroups.FiniteGeneration.OpenSubgroups

/-!
# Automatic continuity for finite solvable quotients

We pull back the derived series of the target. Each step uses
closedness of the abstract commutator in the preceding open subgroup.
This keeps track of the hereditary hypothesis in the induction of
Ribes–Zalesskii, Proposition 4.2.6.
-/

@[expose] public section

namespace ProCGroups

open FiniteGeneration ProC

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

omit [TotallyDisconnectedSpace G] [T2Space G] in
/-- With closed derived group, every finite index subgroup containing
it is open, by strong completeness of the abelianization. -/
theorem isOpen_of_commutator_le (hg : TopologicallyFinitelyGenerated G)
    (hc : IsClosed (commutator G : Set G)) {H : Subgroup G} [H.FiniteIndex]
    (hh : commutator G ≤ H) : IsOpen (H : Set G) := by
  let N := commutator G
  let q := QuotientGroup.mk' N
  let : CommGroup (G ⧸ N) := inferInstanceAs (CommGroup (Group.Abelianization G))
  have : T2Space (G ⧸ N) := QuotientGroup.instT2Space (H := N)
  have hq := topologicallyFinitelyGenerated_of_continuousSurjective
    (ContinuousMonoidHom.quotientMk N) (QuotientGroup.mk'_surjective N) hg
  have : (H.map q).FiniteIndex :=
    Subgroup.FiniteIndex.map_of_surjective H (QuotientGroup.mk'_surjective N)
  have he : (H.map q).comap q = H := by
    rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk', sup_eq_left.mpr hh]
  exact he ▸ (show IsOpen ((H.map q).comap q : Set G) from
    (isStronglyComplete_of_commGroup hq (H.map q)).preimage QuotientGroup.continuous_mk)

/-- For finitely generated profinite groups with closed commutator
in each open subgroup, homomorphisms into finite solvable groups
have open kernel. -/
theorem isOpen_ker_of_solvable (hg : TopologicallyFinitelyGenerated G)
    (hc : ∀ U : Subgroup G, IsOpen (U : Set G) → IsClosed (commutator U : Set U))
    {A : Type v} [Group A] [Finite A] [Group.IsSolvable A] (f : G →* A) :
    IsOpen (f.ker : Set G) := by
  have ho (n : ℕ) : IsOpen ((Subgroup.derivedSeries A n).comap f : Set G) := by
    induction n with
    | zero =>
      rw [Subgroup.derivedSeries_zero, Subgroup.comap_top]
      exact isOpen_univ
    | succ n ih =>
      let U := (Subgroup.derivedSeries A n).comap f
      let V := (Subgroup.derivedSeries A (n + 1)).comap f
      have : CompactSpace U := isCompact_iff_compactSpace.mp (U.isClosed_of_isOpen ih).isCompact
      have hu : TopologicallyFinitelyGenerated U :=
        topologicallyFinitelyGenerated_openSubgroup hg ⟨U, ih⟩
      have he : commutator U ≤ V.subgroupOf U := by
        change commutator U ≤ V.comap U.subtype
        rw [← Subgroup.map_le_iff_le_comap, commutator_def, Subgroup.map_commutator,
          Subgroup.map_top, Subgroup.range_subtype]
        change ⁅U, U⁆ ≤ (Subgroup.derivedSeries A (n + 1)).comap f
        rw [← Subgroup.map_le_iff_le_comap, Subgroup.map_commutator, Subgroup.derivedSeries_succ]
        exact Subgroup.commutator_mono (Subgroup.map_comap_le _ _) (Subgroup.map_comap_le _ _)
      have hv := isOpen_of_commutator_le hu (hc U ih) he
      exact Subgroup.isOpen_mono
        (show (V.subgroupOf U).map U.subtype ≤ V by
          rw [Subgroup.subgroupOf_map_subtype]
          exact inf_le_left) (ih.isOpenMap_subtypeVal _ hv)
  obtain ⟨n, hn⟩ := Group.IsSolvable.solvable (G := A)
  simpa only [hn, MonoidHom.comap_bot] using ho n

/-- Strong completeness criterion for finitely generated prosolvable
groups with hereditarily closed commutator. -/
theorem isStronglyComplete_of_closed_commutators (hg : TopologicallyFinitelyGenerated G)
    (hs : HasOpenNormalBasisInClass FiniteGroupClass.solvable G)
    (hc : ∀ U : Subgroup G, IsOpen (U : Set G) → IsClosed (commutator U : Set U)) :
    IsStronglyComplete G := by
  apply IsStronglyComplete.of_surjective
  intro A _ _ f hf
  have := solvable_of_prosolvable_surjective hs f hf
  exact isOpen_ker_of_solvable hg hc f

end ProCGroups
