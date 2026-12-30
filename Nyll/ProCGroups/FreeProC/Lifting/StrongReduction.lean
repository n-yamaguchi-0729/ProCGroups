/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.Lifting.Admissible
public import Nyll.ProCGroups.FreeProC.Lifting.KernelSeries
public import Nyll.ProCGroups.FreeProC.Lifting.Properties

/-!
# The finite minimal normal test for strong lifting

Ribes–Zalesskii, Lemma 3.5.4. At each strict successor in the
kernel series use the restricted strong lifting property. The
resulting partial solutions are combined by closed subdirect products.
-/

@[expose] public section

namespace ProCGroups.FreeProC.Characterization

open LocalWeight ProC

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    {E : EpimorphismClass.{u}}

open Order
open scoped Cardinal

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] in
/-- Application of the strong lifting test to a transition between
two quotients of a group within the allowed weight bound. -/
theorem HasStrongLiftingProperty.quotientStep_lifts (h : HasStrongLiftingProperty G E)
    {A : Type u} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [CompactSpace A] [T2Space A] [TotallyDisconnectedSpace A]
    {M N : Subgroup A} [M.Normal] [N.Normal] (hle : M ≤ N)
    (hm : IsClosed (M : Set A)) (hn : IsClosed (N : Set A))
    (he : E.Mem (quotientStep hle)) (ha : localWeight A ≤ localWeight G)
    (hs : quotientLocalWeight A N < localWeight G) :
    HasProperLifts G (quotientStep hle) := by
  have : TotallyDisconnectedSpace (A ⧸ N) := totallyDisconnectedSpace_quotient_closedNormal N hn
  have : TotallyDisconnectedSpace (A ⧸ M) := totallyDisconnectedSpace_quotient_closedNormal M hm
  have hle' := (quotientLocalWeight_le M).trans ha
  rw [quotientLocalWeight_eq_localWeight] at hs hle'
  exact h _ (quotientStep_surjective hle) he hs hle'

/-- Strong lifting over finite minimal normal kernels suffices for
the full admissible class. -/
theorem HasStrongLiftingProperty.of_chief (hE : E.Admissible)
    (h : HasStrongLiftingProperty G E.chief) : HasStrongLiftingProperty G E := by
  intro A _ _ _ _ _ _ B _ _ _ _ _ _ α hα he hb ha
  have hκ : ℵ₀ ≤ localWeight G := by
    by_cases hf : Finite G
    · rw [localWeight_of_finite (G := G)] at hb
      exact ((one_le_localWeight B).not_gt hb).elim
    · have : Infinite G := ⟨hf⟩
      exact aleph0_le_localWeight_of_infinite_profiniteGroup G
  obtain ⟨K, μ, hk, hμ, ⟨S⟩⟩ := exists_kernelSeries α
  have hμ' := hμ.trans (Cardinal.ord_le_ord.mpr (max_le hκ ha))
  apply hasProperLifts_of_chiefSeries α hα hk S
  intro i hi hs
  have hki : (S.series i).toSubgroup ≤ α.toMonoidHom.ker := by
    have hle : (S.series i).toSubgroup ≤ (S.series 0).toSubgroup := S.antitone zero_le
    rwa [S.start_eq, ← hk] at hle
  have hm := (S.series (succ i)).isClosed
  have hn := (S.series i).isClosed
  exact h.quotientStep_lifts (S.antitone (le_succ i)) hm hn
    (hE.chief_quotientStep hα he hn hki hm hs
      (FiniteGroupClass.allFinite.finite_of_mem (S.step_mem i hi))) ha
    (localWeight_quotient_kernelSeries_lt hκ α hα hb hk S hμ' hi)

/-- **Ribes–Zalesskii, Lemma 3.5.4.** For an admissible class of
epimorphisms the strong lifting property is equivalent to its
restriction to finite minimal normal kernels. -/
theorem hasStrongLiftingProperty_iff_chief (hE : E.Admissible) :
    HasStrongLiftingProperty G E ↔ HasStrongLiftingProperty G E.chief :=
  ⟨fun h ↦ h.chief, HasStrongLiftingProperty.of_chief hE⟩

end ProCGroups.FreeProC.Characterization
