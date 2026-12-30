/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/
module

public import Nyll.ProCGroups.CrowellExactSequence.Applications.ActualFreeProPBasisNormalizer

/-! # Self-normalization of the whole metabelian image of actual primitive inertia -/

@[expose] public section
noncomputable section

namespace ProCGroups.Completion

open ProCGroups.ProC

universe u

/-- Continuous maps between actual pro-p groups preserve the full closed cyclic subgroup. -/
theorem map_closedCyclic_eq_of_proP
    {G H : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace H] [T2Space H] [TotallyDisconnectedSpace H]
    (p : ℕ) [Fact p.Prime]
    (hG : HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) G)
    (hH : HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) H)
    (f : G →ₜ* H) (x : G) :
    (Subgroup.zpowers x).topologicalClosure.map f.toMonoidHom =
      (Subgroup.zpowers (f x)).topologicalClosure := by
  have h : f.comp (padicPowerHom p hG x) = padicPowerHom p hH (f x) := by
    apply ContinuousMonoidHom.ext
    intro a
    exact map_padicPowerHom p hG hH f x a.toAdd
  rw [← padicPowerHom_range_eq_closure_zpowers p hG x,
    ← padicPowerHom_range_eq_closure_zpowers p hH (f x), ← MonoidHom.range_comp]
  exact congrArg (fun q : Multiplicative ℤ_[p] →ₜ* H => q.toMonoidHom.range) h

end ProCGroups.Completion

namespace ProCGroups.FreeProC

open ProCGroups.ProC ProCGroups.Completion ProCGroups.FiniteStepSolvableQuotients

universe u v
variable {p : ℕ} [Fact p.Prime]
variable {P : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
variable [CompactSpace P] [T2Space P] [TotallyDisconnectedSpace P]
variable {I : Type u} {μ : I → P}

local instance normalizerImageMetabelianTDS : TotallyDisconnectedSpace (MaxSolvQuot P 2) :=
  ProCGroups.totallyDisconnectedSpace_quotient_closedNormal _
    (topDerivedTop_isClosedInst (G := P) (m := 2))

/-- A roots map generating the whole inertia of an actual basis element has a
self-normalizing original metabelian image. -/
theorem actualFreeProPBasis_metabelian_range_self_normalizing
    (hμ : IsEpimorphicallyFreeProCGroupOnConvergingSet
      (C := FiniteGroupClass.pGroup p) I P μ)
    {r : ℕ} (hcard : Cardinal.mk I = r) (i : I)
    {T : Type v} [Group T] [TopologicalSpace T]
    (psi : T →ₜ* P)
    (hgen : (Subgroup.zpowers (μ i)).topologicalClosure = psi.toMonoidHom.range) :
    Subgroup.normalizer
        (((continuousToMaxSolvQuot P 2).comp psi).toMonoidHom.range : Set (MaxSolvQuot P 2)) =
      ((continuousToMaxSolvQuot P 2).comp psi).toMonoidHom.range := by
  have himage : ((continuousToMaxSolvQuot P 2).comp psi).toMonoidHom.range =
      (Subgroup.zpowers (toMaxSolvQuot P 2 (μ i))).topologicalClosure := by
    change ((toMaxSolvQuot P 2).comp psi.toMonoidHom).range = _
    rw [MonoidHom.range_comp, ← hgen]
    exact map_closedCyclic_eq_of_proP p hμ.hasOpenNormalBasisInClass
      (metabelian_hasPGroupOpenNormalBasis P p hμ.hasOpenNormalBasisInClass)
      (continuousToMaxSolvQuot P 2) (μ i)
  rw [himage]
  exact actualFreeProPBasis_closedCyclic_self_normalizing hμ hcard i

end ProCGroups.FreeProC
