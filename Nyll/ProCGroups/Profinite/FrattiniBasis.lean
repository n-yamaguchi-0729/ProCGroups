/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Profinite.FrattiniSeries
public import Nyll.ProCGroups.Profinite.FrattiniOpenness
public import Nyll.ProCGroups.FiniteGeneration.OpenSubgroups

/-!
# The Frattini neighborhood basis in a finitely generated pro-p group
-/

@[expose] public section

namespace ProCGroups.Frattini

open ClassFieldTower.ProP ProC FiniteGroupClass FiniteGeneration
open scoped Topology

universe u

variable {p : ℕ} [Fact p.Prime] {G : Type u} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

/-- Epimorphisms of pro-`p` groups preserve every term of the Frattini
series, in particular for finite quotient projections. -/
theorem map_series {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [T2Space H] [TotallyDisconnectedSpace H] (hG : HasPGroupOpenNormalBasis p G)
    (f : G →ₜ* H) (hf : Function.Surjective f) (n : ℕ) :
    (series G n).map f.toMonoidHom = series H n := by
  induction n with
  | zero => exact Subgroup.map_top_of_surjective _ hf
  | succ n ih =>
    rw [series_succ, series_succ, map_within hG f (isClosed_series G n), ih]

/-- Openness propagates along the Frattini series by finite generation
of open subgroups and the open Frattini criterion. -/
theorem isOpen_series (hG : HasPGroupOpenNormalBasis p G)
    (hg : TopologicallyFinitelyGenerated G) (n : ℕ) :
    IsOpen (series G n : Set G) := by
  induction n with
  | zero => exact isOpen_univ
  | succ n ih =>
    have : CompactSpace (series G n) :=
      isCompact_iff_compactSpace.mp (isClosed_series G n).isCompact
    have hp := HasOpenNormalBasisInClass.of_isClosed_subgroup_of_fullFormation
      (pGroup_fullFormation p) hG _ (isClosed_series G n)
    have hfg : TopologicallyFinitelyGenerated (series G n) :=
      topologicallyFinitelyGenerated_openSubgroup hg ⟨series G n, ih⟩
    have hf := (finitelyGenerated_iff_isOpen_of_pro_p hp).mp hfg
    exact ih.isOpenMap_subtypeVal _ hf

/-- **Ribes–Zalesskii, Proposition 2.8.13.** The Frattini series is a
neighborhood basis at the identity of a finitely generated pro-`p` group. -/
theorem hasBasis_series (hG : HasPGroupOpenNormalBasis p G)
    (hg : TopologicallyFinitelyGenerated G) :
    (𝓝 (1 : G)).HasBasis (fun _ : ℕ ↦ True) (fun n ↦ (series G n : Set G)) := by
  refine ⟨fun W ↦ ⟨fun hW ↦ ?_, ?_⟩⟩
  · obtain ⟨n, hn⟩ := exists_series_subset hW
    exact ⟨n, trivial, hn⟩
  · rintro ⟨n, _, hn⟩
    exact Filter.mem_of_superset ((isOpen_series hG hg n).mem_nhds (Subgroup.one_mem _)) hn

end ProCGroups.Frattini
