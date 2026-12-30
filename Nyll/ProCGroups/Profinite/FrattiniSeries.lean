/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Profinite.FrattiniSubgroups
public import Nyll.ProCGroups.Profinite.FrattiniGeneration
public import Nyll.ProCGroups.ProC.OpenNormalSubgroups.BasisAtOne

/-!
# The Frattini series

The series starts at the whole group in degree zero. In any finite
quotient, the images eventually vanish, even when the group need not
be pro-p. This gives cofinality among neighborhoods of the identity.
-/

@[expose] public section

namespace ProCGroups.Frattini

open ClassFieldTower.ProP ProC
open scoped Topology

variable (G : Type*) [Group G] [TopologicalSpace G]

/-- Iterated profinite Frattini subgroups in the original subgroup lattice. -/
def series : ℕ → Subgroup G
  | 0 => ⊤
  | n + 1 => within (series n)

/-- The zeroth term is the whole group. -/
theorem series_zero : series G 0 = ⊤ := rfl

/-- The next term is the Frattini subgroup of the current term. -/
theorem series_succ (n : ℕ) : series G (n + 1) = within (series G n) := rfl

/-- The Frattini series is descending. -/
theorem series_antitone : Antitone (series G) :=
  antitone_nat_of_succ_le fun _ ↦ within_le _

variable [IsTopologicalGroup G] [CompactSpace G] [T2Space G]

/-- The first term agrees with the Frattini subgroup in the ambient group. -/
theorem series_one : series G 1 = profiniteFrattini G := within_top

/-- Every term of the series is closed. -/
theorem isClosed_series (n : ℕ) : IsClosed (series G n : Set G) := by
  induction n with
  | zero => exact isClosed_univ
  | succ n ih => exact isClosed_within ih

/-- Every term of the series is invariant under continuous automorphisms. -/
theorem topologicallyCharacteristic_series (n : ℕ) :
    (series G n).TopologicallyCharacteristic := by
  induction n with
  | zero => rw [series_zero]; infer_instance
  | succ n ih =>
    apply Subgroup.topologicallyCharacteristic_iff_le_comap.mpr
    intro e
    apply Subgroup.map_le_iff_le_comap.mp
    have h := map_within_le (show G →ₜ* G from ⟨e.toMonoidHom, e.continuous⟩)
      (isClosed_series G n)
    change (series G (n + 1)).map e.toMonoidHom ≤ within ((series G n).map e.toMonoidHom) at h
    rw [Subgroup.topologicallyCharacteristic_iff_map_eq.mp ih e] at h
    exact h

variable {G} [TotallyDisconnectedSpace G]

omit [T2Space G] in
/-- A closed subgroup equal to its own Frattini subgroup is trivial. -/
theorem eq_bot_of_le_within {K : Subgroup G} (hc : IsClosed (K : Set G)) (h : K ≤ within K) :
    K = ⊥ := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hc.isCompact
  have he : (⊥ : Subgroup K) = ⊤ := by
    apply eq_top_of_generates_with_frattini (Y := Set.univ)
      (show IsClosed (↑(⊥ : Subgroup K) : Set K) from isClosed_singleton)
    · exact fun x _ ↦ mem_within.mp (h x.property)
    · rw [Generation.TopologicallyGenerates, Set.union_univ, Subgroup.closure_univ]
      exact top_unique (Subgroup.le_topologicalClosure _)
  exact bot_unique fun x hx ↦ congrArg Subtype.val (Subgroup.mem_bot.mp
    (show (⟨x, hx⟩ : K) ∈ (⊥ : Subgroup K) from he.symm ▸ Subgroup.mem_top _))

omit [TotallyDisconnectedSpace G] in
/-- Every homomorphism into a finite discrete group kills some
term of the series. -/
theorem exists_series_le_ker {H : Type*} [Group H] [TopologicalSpace H] [Finite H]
    [DiscreteTopology H] (f : G →ₜ* H) : ∃ n, series G n ≤ f.toMonoidHom.ker := by
  let X (n : ℕ) := (series G n).map f.toMonoidHom
  have hfin : (Set.range X).Finite := Set.toFinite _
  obtain ⟨_, ⟨n, rfl⟩, hmin⟩ := hfin.exists_minimal (Set.range_nonempty X)
  have hle : X n ≤ X (n + 1) :=
    hmin ⟨n + 1, rfl⟩ (Subgroup.map_mono (within_le _))
  have he := eq_bot_of_le_within (isClosed_discrete (X n : Set H))
    (hle.trans (map_within_le f (isClosed_series G n)))
  exact ⟨n, (Subgroup.map_eq_bot_iff _).mp he⟩

/-- Every neighborhood of the identity contains a term of the Frattini series. -/
theorem exists_series_subset {W : Set G} (hW : W ∈ 𝓝 (1 : G)) :
    ∃ n, (series G n : Set G) ⊆ W := by
  obtain ⟨V, hvw, hv, h1⟩ := mem_nhds_iff.mp hW
  obtain ⟨U, hu⟩ := exists_openNormalSubgroup_sub_open_nhds_of_one hv h1
  obtain ⟨n, hn⟩ := exists_series_le_ker (OpenNormalSubgroup.quotientProj U)
  exact ⟨n, fun x hx ↦ hvw (hu ((QuotientGroup.eq_one_iff x).mp (hn hx)))⟩

omit [T2Space G] [TotallyDisconnectedSpace G] in
/-- In a finite discrete group the Frattini series reaches the trivial
subgroup in finitely many steps. -/
theorem exists_series_eq_bot [DiscreteTopology G] : ∃ n, series G n = ⊥ := by
  obtain ⟨n, hn⟩ := exists_series_subset
    ((isOpen_discrete ({1} : Set G)).mem_nhds (Set.mem_singleton _))
  exact ⟨n, bot_unique hn⟩

/-- The Frattini series has trivial intersection in any profinite group. -/
theorem iInf_series_eq_bot : (⨅ n, series G n) = ⊥ := by
  apply bot_unique
  intro x hx
  by_contra hn
  have hne : (1 : G) ≠ x := fun h ↦ hn (Subgroup.mem_bot.mpr h.symm)
  obtain ⟨n, h⟩ := exists_series_subset
    (isClosed_singleton.isOpen_compl.mem_nhds (Set.mem_compl_singleton_iff.mpr hne))
  exact h (Subgroup.mem_iInf.mp hx n) rfl

end ProCGroups.Frattini
