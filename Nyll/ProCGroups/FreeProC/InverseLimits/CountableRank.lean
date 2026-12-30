/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.InverseLimits.FiniteProblems
public import Nyll.ProCGroups.FreeProC.InverseLimits.StableProjections

/-!
# Countably generated inverse limits of free pro-C groups
-/

@[expose] public section

namespace ProCGroups.InverseSystems.InverseSystem

open FiniteGeneration Generation FreeProC FreeProC.Characterization ProC LocalWeight
open scoped Cardinal

universe u

variable {I : Type u} [Preorder I] [Nonempty I] (S : InverseSystem.{u, u} (I := I))
    [∀ i, Group (S.X i)] [IsGroupSystem S] [∀ i, IsTopologicalGroup (S.X i)]
    [∀ i, CompactSpace (S.X i)] [∀ i, T2Space (S.X i)]
    [∀ i, TotallyDisconnectedSpace (S.X i)]
    (hdir : Directed (· ≤ ·) (id : I → I))
    (hsurj : ∀ {i j : I} (hij : i ≤ j), Function.Surjective (S.map hij))
    {C : FiniteGroupClass.{u}} (hC : C.Formation)
    (hfree : ∀ i, ∃ j, i ≤ j ∧ ∃ κ, IsFreeOfRank C (S.X j) κ)

include hdir hsurj hC hfree

/-- **Ribes–Zalesskii, Theorem 3.5.15.** A surjective inverse limit
of free pro-`C` groups is free whenever its convergent generator rank
is countable. It suffices to have free stages cofinally. -/
theorem isFreeOfRank_of_cofinal_free_stages {κ : Cardinal.{u}}
    (hr : convergentGeneratorRank S.inverseLimit = some κ) (hκ : κ ≤ ℵ₀) :
    IsFreeOfRank C S.inverseLimit κ := by
  rcases hκ.eq_or_lt with h | h
  · have hn : ¬TopologicallyFinitelyGenerated S.inverseLimit :=
      fun hf ↦ ((convergentGeneratorRank_lt_aleph0_iff hr).mpr hf).ne h
    have hw := (convergentGeneratorRank_eq_localWeight hr h.ge).symm.trans h
    rw [h]
    exact S.isFreeOfRank_aleph0_of_not_finitelyGenerated hdir hsurj hC hfree hn hw
  · have hf := (convergentGeneratorRank_lt_aleph0_iff hr).mp h
    rw [Option.some.inj (hr.symm.trans (convergentGeneratorRank_of_finitelyGenerated hf))]
    exact S.isFreeOfRank_of_finitelyGenerated hdir hsurj hC hfree hf

/-- A countable open normal basis at one gives a countable converging
free basis without a prior choice of any generators of the limit. -/
theorem exists_countable_free_basis (hb : HasCountableOpenNormalBasisAtOne S.inverseLimit) :
    ∃ (X : Type u) (ι : X → S.inverseLimit), Countable X ∧
      IsEpimorphicallyFreeProCGroupOnConvergingSet (C := C) X S.inverseLimit ι := by
  obtain ⟨Y, _, hr⟩ := exists_generators_convergentGeneratorRank (G := S.inverseLimit)
  have hc := (convergentGeneratorRank_le_aleph0_iff hr).mpr hb
  obtain ⟨ι, hι⟩ :=
    (S.isFreeOfRank_of_cofinal_free_stages hdir hsurj hC hfree hr hc).exists_basis (X := Y) rfl
  exact ⟨Y, ι, Cardinal.mk_le_aleph0_iff.mp hc, hι⟩

end ProCGroups.InverseSystems.InverseSystem
