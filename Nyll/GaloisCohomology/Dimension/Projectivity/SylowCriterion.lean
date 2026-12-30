/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.Dimension.Projectivity.FreeCriterion
public import Nyll.GaloisCohomology.Dimension.Sylow

/-!
# Detecting projectivity on Sylow subgroups

At each prime the dimension bound may be checked on any one
profinite Sylow subgroup, where it is equivalent to freeness.
-/

@[expose] public section

namespace ContinuousCohomology

open ProCGroups ProCGroups.ProC ProCGroups.Categorical
open FreeProC.Characterization FreeProC.Characterization.EpimorphismClass FiniteGroupClass

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

/-- The p-dimension of a profinite group is at most one exactly when
a specified p-Sylow subgroup is free pro-p. -/
theorem pDimension_le_one_iff_free_sylow {p : ℕ} [Fact p.Prime]
    {P : Subgroup G} (hP : IsProfiniteSylow p P) :
    pDimension G p ≤ 1 ↔
      letI : CompactSpace P := hP.isClosed.isClosedEmbedding_subtypeVal.compactSpace
      IsFreeProP P p := by
  have : CompactSpace P := hP.isClosed.isClosedEmbedding_subtypeVal.compactSpace
  rw [pDimension_eq_sylow hP]
  exact (isFreeProP_iff_pDimension_le_one hP.proP).symm

/-- **Ribes–Zalesskii, Corollary 7.7.6.** A profinite group is projective
if and only if at each prime it has a free pro-p Sylow subgroup. -/
theorem projective_iff_exists_free_sylow :
    HasWeakLiftingProperty G (proC allFinite) ↔
      ∀ p : ℕ, [Fact p.Prime] → ∃ (P : Subgroup G) (hP : IsProfiniteSylow p P),
        letI : CompactSpace P := hP.isClosed.isClosedEmbedding_subtypeVal.compactSpace
        IsFreeProP P p := by
  rw [← dimension_le_one_iff_projective]
  constructor
  · intro hd p hp
    obtain ⟨P, hP⟩ := exists_profiniteSylow G p
    exact ⟨P, hP, (pDimension_le_one_iff_free_sylow hP).mp
      ((le_iSup (fun q : Nat.Primes ↦ pDimension G q.val) ⟨p, hp.out⟩).trans hd)⟩
  intro h
  refine iSup_le fun p : Nat.Primes ↦ ?_
  have : Fact p.val.Prime := ⟨p.property⟩
  obtain ⟨P, hP, hf⟩ := h p.val
  exact (pDimension_le_one_iff_free_sylow hP).mpr hf

/-- The Sylow criterion is independent of the choice at each prime. -/
theorem projective_iff_all_sylows_free :
    HasWeakLiftingProperty G (proC allFinite) ↔
      ∀ p : ℕ, [Fact p.Prime] → ∀ (P : Subgroup G) (hP : IsProfiniteSylow p P),
        letI : CompactSpace P := hP.isClosed.isClosedEmbedding_subtypeVal.compactSpace
        IsFreeProP P p := by
  constructor
  · intro h p hp P hP
    rw [← dimension_le_one_iff_projective] at h
    exact (pDimension_le_one_iff_free_sylow hP).mp
      ((le_iSup (fun q : Nat.Primes ↦ pDimension G q.val) ⟨p, hp.out⟩).trans h)
  intro h
  apply projective_iff_exists_free_sylow.mpr
  intro p _
  obtain ⟨P, hP⟩ := exists_profiniteSylow G p
  exact ⟨P, hP, h p P hP⟩

end ContinuousCohomology
