/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CrowellExactSequence.Applications.ActualFreeProPBasisRigidity
public import Nyll.ProCGroups.GroupTheory.OuterAutomorphismWitness

/-!
# Outer-class IA rigidity on the original marked group

This is the marked-basis IA theorem with the actual outer-automorphism quotient as
hypothesis and actual inner-subgroup membership as conclusion. All abelian hypotheses use
the original quotient projection.
-/

@[expose] public section

namespace ProCGroups.FreeProC

open ProCGroups.ProC ProCGroups.Completion ProCGroups.FiniteStepSolvableQuotients

universe u

variable {p : ℕ} [Fact p.Prime]
variable {P : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
variable [CompactSpace P] [T2Space P] [TotallyDisconnectedSpace P]
variable {I : Type u} {μ : I → P}
variable (hμ : IsEpimorphicallyFreeProCGroupOnConvergingSet
  (C := FiniteGroupClass.pGroup p) I P μ)

local notation "𝓜" => MaxSolvQuot P 2
local notation "A" => metabelianAbelianProjection P
local notation "hM" => metabelian_hasPGroupOpenNormalBasis P p hμ.hasOpenNormalBasisInClass
local notation "hA" => abelianization_hasPGroupOpenNormalBasis P p hμ.hasOpenNormalBasisInClass

local instance : TotallyDisconnectedSpace 𝓜 :=
  ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
    (topDerivedTop P 2) (inferInstance : IsClosed (topDerivedTop P 2 : Set P))

local instance : TotallyDisconnectedSpace (TopologicalAbelianization P) :=
  ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
    (Subgroup.closedCommutator P) (Subgroup.isClosed_closedCommutator P)

/-- Actual commuting outer classes and identity on the original abelian quotient force innerness. -/
theorem actualFreeProPBasis_IA_inner_of_commuting_outer_classes
    {r : ℕ} (hcard : Cardinal.mk I = r) (hr : 2 ≤ r) (i : I)
    (φ ψ : 𝓜 ≃ₜ* 𝓜) (q : ℤ_[p]ˣ) (hq : ¬ IsOfFinOrder q)
    (hφ : ∀ g : 𝓜,
      A (φ g) = padicPowerHom p hA (A g) (Multiplicative.ofAdd (q : ℤ_[p])))
    (hψ : ∀ g : 𝓜, A (ψ g) = A g)
    (hx : φ (toMaxSolvQuot P 2 (μ i)) =
      padicPowerHom p hM (toMaxSolvQuot P 2 (μ i))
        (Multiplicative.ofAdd (q : ℤ_[p])))
    (houter : Commute (MulAut.toOuter 𝓜 φ.toMulEquiv) (MulAut.toOuter 𝓜 ψ.toMulEquiv)) :
    ψ.toMulEquiv ∈ MulAut.innerSubgroup 𝓜 := by
  obtain ⟨d, hd⟩ := actualFreeProPBasis_IA_is_inner hμ hcard hr i
    (ContinuousMonoidHom.toContinuousMonoidHom φ)
    (ContinuousMonoidHom.toContinuousMonoidHom ψ) q hq hφ hψ hx
    ((MulAut.commute_toOuter_iff φ.toMulEquiv ψ.toMulEquiv).mp houter)
  refine ⟨d, ?_⟩
  apply MulEquiv.ext
  intro g
  exact (hd g).symm

end ProCGroups.FreeProC
