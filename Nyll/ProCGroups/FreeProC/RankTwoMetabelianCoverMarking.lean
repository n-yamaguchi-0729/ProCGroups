/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.FullMetabelianDerivedKernel
public import Nyll.ProCGroups.FreeProC.FreeMetabelianFromAbelianCoverCharacters
public import Nyll.ProCGroups.FreeProC.MarkedFreeProfiniteSurjection
public import Nyll.ProCGroups.FiniteStepSolvableQuotients.SlimnessAndTorsion

/-! # Marked rank-two metabelian groups from abelian cover characters -/

public section

open ProCGroups.ProC ProCGroups.Completion ProCGroups.FiniteStepSolvableQuotients
open scoped commutatorElement IsMulCommutative

namespace ProCGroups.FreeProC

universe u

open Abelian

/-- The marked rank-two metabelian quotient follows from its abelian coordinates,
one normal peripheral generator, and cyclic character counts on abelian covers. -/
theorem exists_rankTwoMetabelianMarking_of_abelianCoverCharacters
    {F G : Type u} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [TotallyDisconnectedSpace G]
    {μ : ULift.{u} (Fin 2) → F}
    (hF : IsEpimorphicallyFreeProCGroupOnConvergingSet (C := FiniteGroupClass.allFinite)
      (ULift.{u} (Fin 2)) F μ)
    (c : TopologicalAbelianization G ≃ₜ*
      (ULift.{u} (Fin 2) → ULift.{u} (Multiplicative ProfiniteInteger)))
    [IsMulCommutative (Subgroup.closedCommutator G)]
    (hMet : topDerivedTop G 2 = ⊥) (z : G)
    (hz : Subgroup.closedCommutator G =
      (Subgroup.normalClosure ({z} : Set G)).topologicalClosure)
    (hcard : ∀ V : OpenNormalSubgroup G, Subgroup.closedCommutator G ≤ (V : Subgroup G) →
      ∀ (p : ℕ) [Fact p.Prime] (n : ℕ),
        Nat.card ((V : Subgroup G) →ₜ* Multiplicative (ZMod (p ^ n))) =
          (p ^ n) ^ (1 + (V : Subgroup G).index)) :
    let q := continuousToMaxSolvQuot F 2
    let J := (Subgroup.zpowers ⁅q (μ (ULift.up 0)), q (μ (ULift.up 1))⁆).topologicalClosure
    ∃ e : MaxSolvQuot F 2 ≃ₜ* G,
      J.map e.toMulEquiv.toMonoidHom = (Subgroup.zpowers z).topologicalClosure := by
  intro q J
  let C : FiniteGroupClass.{u} := FiniteGroupClass.allFinite
  let : Fact C.Variety := ⟨⟨FiniteGroupClass.allFinite_subgroupClosed,
    FiniteGroupClass.allFinite_quotientClosed,
    FiniteGroupClass.allFinite_formation.finiteProductClosed⟩⟩
  let : Fact C.IsomClosed := ⟨FiniteGroupClass.allFinite_isomClosed⟩
  obtain ⟨f, a, hf, hfAb, hzpow⟩ := exists_markedFreeProfiniteSurjection
    (hF.isFreeProCGroup_of_finite C) c z hz
  obtain ⟨E, hE⟩ := exists_continuousMulEquiv_freeMetabelian_of_abelianCoverCharacters
    hF f hf hfAb hMet (by
      intro V hV p hp n
      simpa only [Nat.card_ulift, Nat.card_fin, show (2 : ℕ) = 1 + 1 from rfl,
        _root_.ReidemeisterSchreier.Schreier.rankTransform_succ, mul_one] using hcard V hV p n)
  obtain ⟨B, hB⟩ := exists_fullMetabelianQuotientEquivMaxSolv F
  let e := B.symm.trans E
  have he (g : F) : e (q g) = f g := by
    change E (B.symm (toMaxSolvQuot F 2 g)) = _
    rw [← hB g, B.symm_apply_apply, hE]
  refine ⟨e, ?_⟩
  change (Subgroup.zpowers ⁅q (μ (ULift.up 0)), q (μ (ULift.up 1))⁆).topologicalClosure.map
    e.toMulEquiv.toMonoidHom = _
  rw [Subgroup.map_topologicalClosure_eq_of_continuousMulEquiv e, MonoidHom.map_zpowers]
  change (Subgroup.zpowers (e ⁅q (μ (ULift.up 0)), q (μ (ULift.up 1))⁆)).topologicalClosure = _
  rw [← map_commutatorElement q, he, hzpow]
  exact closure_zpowers_profiniteUnitPower z a

end ProCGroups.FreeProC
