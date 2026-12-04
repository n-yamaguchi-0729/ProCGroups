/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CrowellExactSequence.Applications.ActualFreeProPBasisRigidity
public import Nyll.ProCGroups.CrowellExactSequence.Applications.ProPGeneratorNormalizer
public import Nyll.ProCGroups.Completion.PadicPowerRange

/-!
# The original marked basis subgroup is self-normalizing

This identifies the whole closed cyclic subgroup in the actual metabelian group with the
actual p-adic power subgroup before applying the proved normalizer theorem. It therefore
applies to the full inertia images in the curve basis theorem, not merely to one nontrivial
element of inertia.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.FreeProC

open ProCGroups.ProC ProCGroups.Completion ProCGroups.FiniteStepSolvableQuotients
open CrowellExactSequence

universe u

variable {p : ℕ} [Fact p.Prime]
variable {P : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
variable [CompactSpace P] [T2Space P] [TotallyDisconnectedSpace P]
variable {I : Type u} {μ : I → P}
variable (hμ : IsEpimorphicallyFreeProCGroupOnConvergingSet
  (C := FiniteGroupClass.pGroup p) I P μ)

local notation "𝓜" => MaxSolvQuot P 2
local notation "S" => actualFreeProPBasisData hμ

local instance : TotallyDisconnectedSpace 𝓜 :=
  ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
    (topDerivedTop P 2) (inferInstance : IsClosed (topDerivedTop P 2 : Set P))

include hμ in
/-- The full closed cyclic subgroup of a marked free generator is self-normalizing. -/
theorem actualFreeProPBasis_closedCyclic_self_normalizing
    {r : ℕ} (hcard : Cardinal.mk I = r) (i : I) :
    Subgroup.normalizer
      ((Subgroup.zpowers (toMaxSolvQuot P 2 (μ i))).topologicalClosure : Set 𝓜) =
        (Subgroup.zpowers (toMaxSolvQuot P 2 (μ i))).topologicalClosure := by
  let k : ULift.{u} (Fin r) := ULift.up (freeProCChosenBasisEquivOfBasisCard S hcard i)
  have hk : freeProPChosenMetabelianGenerator p S hcard k =
      toMaxSolvQuot P 2 (μ i) := by
    change toMaxSolvQuot P 2 (μ ((freeProCChosenBasisEquivOfBasisCard S hcard).symm
      (freeProCChosenBasisEquivOfBasisCard S hcard i))) = toMaxSolvQuot P 2 (μ i)
    rw [Equiv.symm_apply_apply]
  have hI : freeProPGeneratorPowerSubgroup p S hcard k =
      (Subgroup.zpowers (toMaxSolvQuot P 2 (μ i))).topologicalClosure := by
    rw [freeProPGeneratorPowerSubgroup, hk, padicPowerHom_range_eq_closure_zpowers]
  simpa only [hI] using freeProPGeneratorPowerSubgroup_self_normalizing p S hcard k

end ProCGroups.FreeProC
