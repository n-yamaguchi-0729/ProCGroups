/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CrowellExactSequence.Applications.ProPIARigidity
public import Nyll.ProCGroups.GroupTheory.OuterAutomorphismWitness

/-!
# IA rigidity with the actual outer quotient as hypothesis

The group-theoretic IA theorem is stated here for actual continuous automorphisms, with
commutation in the actual quotient Aut/Inn and membership in the actual inner automorphism
subgroup as conclusion.
-/

@[expose] public section

namespace CrowellExactSequence

open ProCGroups ProCGroups.ProC ProCGroups.FreeProC ProCGroups.Completion
open ProCGroups.FiniteStepSolvableQuotients

universe u

variable (p : ℕ) [Fact p.Prime]
variable (sourceData : EpimorphicallyFreeProCGroupOnConvergingSetData.{u, u}
  (FiniteGroupClass.pGroup p))
variable {r : ℕ} (hbasis : Cardinal.mk sourceData.basis = r)

local notation "𝓜" => MaxSolvQuot sourceData.carrier 2
local notation "𝓐" => TopologicalAbelianization sourceData.carrier
local notation "x" => freeProPChosenMetabelianGenerator p sourceData hbasis

local instance : TotallyDisconnectedSpace 𝓜 :=
  ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
    (topDerivedTop sourceData.carrier 2) (inferInstance : IsClosed
      (topDerivedTop sourceData.carrier 2 : Set sourceData.carrier))

local instance : TotallyDisconnectedSpace 𝓐 :=
  ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
    (Subgroup.closedCommutator sourceData.carrier)
    (Subgroup.isClosed_closedCommutator sourceData.carrier)

/-- Identity on actual abelianization and commuting actual outer classes force the original
continuous automorphism to be inner. -/
theorem freeProPMetabelian_IA_inner_of_commuting_outer_classes
    (hr : 2 ≤ r) (i : ULift.{u} (Fin r))
    (φ ψ : 𝓜 ≃ₜ* 𝓜) (q : ℤ_[p]ˣ) (hq : ¬ IsOfFinOrder q)
    (hφ : ∀ a : 𝓐, freeProPMetabelianAbelianMap p sourceData hbasis
        (ContinuousMonoidHom.toContinuousMonoidHom φ) a =
      padicPowerHom p (freeProPAbelian_hasOpenNormalBasis p sourceData) a
        (Multiplicative.ofAdd (q : ℤ_[p])))
    (hψ : ∀ a : 𝓐, freeProPMetabelianAbelianMap p sourceData hbasis
      (ContinuousMonoidHom.toContinuousMonoidHom ψ) a = a)
    (hx : φ (x i) = padicPowerHom p (freeProPMetabelian_hasOpenNormalBasis p sourceData)
      (x i) (Multiplicative.ofAdd (q : ℤ_[p])))
    (houter : Commute (MulAut.toOuter 𝓜 φ.toMulEquiv) (MulAut.toOuter 𝓜 ψ.toMulEquiv)) :
    ψ.toMulEquiv ∈ MulAut.innerSubgroup 𝓜 := by
  have hcomm := (MulAut.commute_toOuter_iff φ.toMulEquiv ψ.toMulEquiv).mp houter
  obtain ⟨d, hd⟩ := freeProPMetabelian_IA_is_inner_of_outer_commutation p sourceData hbasis
    hr i (ContinuousMonoidHom.toContinuousMonoidHom φ)
    (ContinuousMonoidHom.toContinuousMonoidHom ψ) q hq hφ hψ hx hcomm
  refine ⟨d, ?_⟩
  apply MulEquiv.ext
  intro g
  exact (hd g).symm

end CrowellExactSequence
