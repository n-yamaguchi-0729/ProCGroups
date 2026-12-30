/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.Subdirect.QuotientGraphs
public import Nyll.ProCGroups.FreeProC.Subdirect.QuotientWeight
public import Nyll.ProCGroups.FreeProC.Subdirect.RefinementSeries

/-!
# Controlling both quotient weights along a refinement
-/

@[expose] public section

namespace ProCGroups.FreeProC.Characterization

universe u

variable {G H : Type u} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    {R T : Subgroup (G × H)}

open LocalWeight Order
open scoped Cardinal

variable [IsTopologicalGroup H] [CompactSpace H] [T2Space H]

/-- Both quotient weights of a closed subdirect product coincide. -/
theorem IsClosedSubdirect.quotientWeight_eq [CompactSpace G] [T2Space G]
    (hR : IsClosedSubdirect R) :
    quotientLocalWeight G R.goursatFst = quotientLocalWeight H R.goursatSnd := by
  have := hR.normal_fst
  have := hR.normal_snd
  obtain ⟨e, _⟩ := hR.quotient_equiv
  rw [quotientLocalWeight_eq_localWeight, quotientLocalWeight_eq_localWeight]
  exact localWeight_congr e

/-- Finite changes in the right kernel preserve small quotient weight
up to the initial ordinal of the weight bound. -/
theorem RefinementSeries.quotientWeight_lt [TotallyDisconnectedSpace H]
    (S : RefinementSeries R) {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) {μ : Ordinal.{u}}
    (hμ : μ < κ.ord) (h₀ : quotientLocalWeight H R.goursatSnd < κ)
    (hf : ∀ i < μ, Finite ((S.stage i).goursatSnd ⧸
      (S.stage (succ i)).goursatSnd.subgroupOf (S.stage i).goursatSnd)) :
    quotientLocalWeight H (S.stage μ).goursatSnd < κ := by
  let F : Ordinal.{u} → ClosedNormalSubgroupData H := fun i ↦
    ⟨⟨(S.stage i).goursatSnd, (S.subdirect i).closed_snd⟩, (S.subdirect i).normal_snd⟩
  refine quotientLocalWeight_lt_of_series hκ hμ F ?_
    (fun i hi ↦ ⟨goursatSnd_mono (S.antitone (le_succ i)), hf i hi⟩) ?_
  · change quotientLocalWeight H (S.stage 0).goursatSnd < κ
    rwa [S.start_eq]
  · intro j _ hj
    change (S.stage j).goursatSnd = ⨅ i : Set.Iio j, (S.stage i.val).goursatSnd
    rw [S.limit_eq j hj, goursatSnd_iInf]

end ProCGroups.FreeProC.Characterization
