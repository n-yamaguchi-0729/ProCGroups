/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Basic.Definitions
public import Mathlib.GroupTheory.Torsion
public import Mathlib.RingTheory.Finiteness.Basic

/-!
# Discrete modules over compact rings

Finite generation and finiteness agree for submodules in the discrete case.
The compactness argument also applies to noncommutative coefficient rings.
See Ribes–Zalesskii, Lemma 5.1.1(a).
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

variable {R : Type*} [Ring R] [TopologicalSpace R] [CompactSpace R]
  {M : Type*} [AddCommGroup M] [TopologicalSpace M] [Module R M]
  [IsTopologicalAddGroup M] [ContinuousSMul R M]

/-- A finite set generates a compact submodule over any compact coefficient ring. -/
theorem isCompact_span_of_finite (R : Type*) [Ring R] [TopologicalSpace R] [CompactSpace R]
    [Module R M] [ContinuousSMul R M] {s : Set M} (hs : s.Finite) :
    IsCompact (Submodule.span R s : Set M) := by
  induction s, hs using Set.Finite.induction_on with
  | empty =>
    rw [Submodule.span_empty]
    exact isCompact_singleton
  | @insert a s _ _ ih =>
    rw [Submodule.span_insert, Submodule.coe_sup, Submodule.span_singleton_eq_range]
    exact (isCompact_range (continuous_id.smul (continuous_const (y := a)))).add ih

variable [DiscreteTopology M]

/-- A discrete submodule over compact coefficients is finitely generated if and only
if it is finite. -/
theorem discreteSubmodule_fg_iff_finite (S : Submodule R M) : S.FG ↔ Finite S := by
  constructor
  · rintro ⟨s, hs⟩
    rw [← hs]
    exact (isCompact_span_of_finite R s.finite_toSet).finite_of_discrete
  · intro h
    have hs := Submodule.fg_span (R := R) (Set.toFinite (S : Set M))
    rw [Submodule.span_eq] at hs
    exact hs

variable (R) in
/-- Every finite subset lies in a finite submodule. -/
theorem exists_finite_submodule_containing {s : Set M} (hs : s.Finite) :
    ∃ S : Submodule R M, Finite S ∧ s ⊆ S :=
  ⟨Submodule.span R s, (discreteSubmodule_fg_iff_finite _).mp (Submodule.fg_span hs),
    Submodule.subset_span⟩

variable (R M) in
/-- A discrete module is the union of its finite submodules
(Ribes–Zalesskii, Lemma 5.1.1(a)). -/
theorem discreteModule_iUnion_finite :
    (⋃ S : {S : Submodule R M // Finite S}, (S.val : Set M)) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨S, hf, hs⟩ := exists_finite_submodule_containing R (Set.finite_singleton x)
  exact Set.mem_iUnion.mpr ⟨⟨S, hf⟩, hs rfl⟩

variable (R M) in
include R in
/-- A discrete module over a compact ring is torsion as an additive group
(Ribes–Zalesskii, Lemma 5.1.1(a)). -/
theorem discreteModule_isAddTorsion : IsAddTorsion M := by
  intro x
  obtain ⟨S, hf, hs⟩ := exists_finite_submodule_containing R (Set.finite_singleton x)
  let y : S := ⟨x, hs rfl⟩
  obtain ⟨n, hn, he⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (isOfFinAddOrder_of_finite y)
  exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn,
    (map_nsmul S.subtype n y).symm.trans
      ((congrArg S.subtype he).trans (map_zero S.subtype))⟩

end CompletedGroupAlgebra
