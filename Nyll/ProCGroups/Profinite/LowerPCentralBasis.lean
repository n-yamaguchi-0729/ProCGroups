/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Profinite.LowerPCentralFinite
public import Nyll.ProCGroups.Profinite.FrattiniBasis

/-!
# Neighborhoods from the lower p-central series

Finite quotients give cofinality. For openness in the finitely
generated case we compare the series with the Frattini series.
-/

@[expose] public section

namespace ProCGroups

open ClassFieldTower.ProP FiniteGroupClass FiniteGeneration ProC ProC.OpenNormalSubgroup
open scoped Topology

variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

/-- Every neighborhood in a pro-p group contains a term of the
lower p-central series. -/
theorem exists_lowerPCentral_subset (hG : HasPGroupOpenNormalBasis p G)
    {W : Set G} (hw : W ∈ 𝓝 (1 : G)) : ∃ n, (lowerPCentral p G n : Set G) ⊆ W := by
  obtain ⟨V, hv, ho, h1⟩ := mem_nhds_iff.mp hw
  obtain ⟨U, hu, _, hq⟩ := hG V ho h1
  obtain ⟨n, hn⟩ := exists_lowerPCentral_eq_bot hq
  rw [← map_lowerPCentral p (quotientProj U) (quotientProj_surjective U) n] at hn
  exact ⟨n, fun x hx ↦ hv (hu (quotientProj_eq_one_iff.mp
    ((Subgroup.map_eq_bot_iff _).mp hn hx)))⟩

variable [T2Space G] [TotallyDisconnectedSpace G]

/-- The Frattini series descends at least as fast as the lower p-central series. -/
theorem frattiniSeries_le_lowerPCentral (hG : HasPGroupOpenNormalBasis p G) (n : ℕ) :
    Frattini.series G n ≤ lowerPCentral p G n := by
  induction n with
  | zero => exact le_top
  | succ n ih =>
    let K := Frattini.series G n
    have hc : IsClosed (K : Set G) := Frattini.isClosed_series G n
    have : CompactSpace K := isCompact_iff_compactSpace.mp hc.isCompact
    have hk := HasOpenNormalBasisInClass.of_isClosed_subgroup_of_fullFormation
      (pGroup_fullFormation p) hG K hc
    change (profiniteFrattini K).map K.subtype ≤ lowerPStep p (lowerPCentral p G n)
    rw [profiniteFrattini_eq_closedPowerCommutator hk, closedPowerCommutator]
    apply Subgroup.map_topologicalClosure_le_of_map_le continuous_subtypeVal _
      (isClosed_lowerPStep _ _)
    rw [Subgroup.map_sup, Subgroup.map_subtype_commutator, powerSubgroup, MonoidHom.map_closure]
    refine sup_le ?_ ((Subgroup.commutator_mono ih le_top).trans (commutator_le_lowerPStep p _))
    rw [Subgroup.closure_le]
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    exact pow_mem_lowerPStep p (ih x.property)

/-- In a finitely generated pro-p group the lower p-central series is open. -/
theorem isOpen_lowerPCentral (hG : HasPGroupOpenNormalBasis p G)
    (hg : TopologicallyFinitelyGenerated G) (n : ℕ) : IsOpen (lowerPCentral p G n : Set G) :=
  Subgroup.isOpen_mono (frattiniSeries_le_lowerPCentral hG n) (Frattini.isOpen_series hG hg n)

/-- **Ribes–Zalesskii, Exercise 2.8.14(e).** The lower p-central series
is a basis of open neighborhoods of the identity. -/
theorem hasBasis_lowerPCentral (hG : HasPGroupOpenNormalBasis p G)
    (hg : TopologicallyFinitelyGenerated G) :
    (𝓝 (1 : G)).HasBasis (fun _ : ℕ ↦ True) (fun n ↦ (lowerPCentral p G n : Set G)) := by
  refine ⟨fun W ↦ ⟨fun hW ↦ ?_, ?_⟩⟩
  · obtain ⟨n, hn⟩ := exists_lowerPCentral_subset hG hW
    exact ⟨n, trivial, hn⟩
  · rintro ⟨n, _, hn⟩
    exact Filter.mem_of_superset ((isOpen_lowerPCentral hG hg n).mem_nhds (Subgroup.one_mem _)) hn

end ProCGroups
