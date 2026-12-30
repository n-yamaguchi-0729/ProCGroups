/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.MaximalAbelianProP
public import Nyll.ProCGroups.ProC.MaximalQuotients.Definitions
public import Nyll.ProCGroups.Topologies.ContinuousMulEquiv
public import Nyll.ProCGroups.FiniteStepSolvableQuotients.ActualMetabelianAbelianization

/-!
# Abelianization of an actual maximal pro-p quotient

The two original universal quotient constructions are canonically equivalent. The comparison
is the original projection on representatives and is natural for compatible continuous
actions. It connects retained cover coefficients to the primary arithmetic weight theorem on
the full geometric cover.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.Abelian

open ProCGroups.ProC ProCGroups.FiniteStepSolvableQuotients

universe u

variable (p : ℕ) [Fact p.Prime]
variable {G Q : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
variable [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
variable [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]

/-- The actual primary abelian quotient agrees with the abelianization of
any actual maximal pro-p quotient, through the original projection. -/
noncomputable def maximalProPAbelianizationEquiv
    (π : G →ₜ* Q) (hπ : IsMaximalProCQuotient (FiniteGroupClass.pGroup p) π.toMonoidHom) :
    AbelianProPQuotient p G ≃ₜ* TopologicalAbelianization Q := by
  let hA := abelianization_hasPGroupOpenNormalBasis Q p hπ.hasOpenNormalBasisInClass
  let f := AbelianProPQuotient.lift p ((TopologicalAbelianization.mkₜ Q).comp π) hA
  apply ContinuousMulEquiv.ofBijectiveCompactToT2 f.toMonoidHom f.continuous
  constructor
  · obtain ⟨l, hl, _⟩ := hπ.existsUnique_lift
      (AbelianProPQuotient.hasOpenNormalBasisInClass p G)
      (AbelianProPQuotient.mk p G).toMonoidHom (AbelianProPQuotient.mk p G).continuous
    let g := TopologicalAbelianization.lift (⟨l, hl.1⟩ : Q →ₜ* AbelianProPQuotient p G)
    have hleft (z : AbelianProPQuotient p G) : g (f z) = z := by
      obtain ⟨x, rfl⟩ := AbelianProPQuotient.surjective_mk p G z
      change l (π x) = AbelianProPQuotient.mk p G x
      exact DFunLike.congr_fun hl.2 x
    intro x y hxy
    exact (hleft x).symm.trans ((congrArg g hxy).trans (hleft y))
  · intro a
    obtain ⟨q, rfl⟩ := TopologicalAbelianization.surjective_mk Q a
    obtain ⟨x, rfl⟩ := hπ.surjective_π q
    exact ⟨AbelianProPQuotient.mk p G x, rfl⟩

/-- The canonical comparison evaluates on the original group representatives. -/
theorem maximalProPAbelianizationEquiv_apply_mk
    (π : G →ₜ* Q) (hπ : IsMaximalProCQuotient (FiniteGroupClass.pGroup p) π.toMonoidHom)
    (x : G) :
    maximalProPAbelianizationEquiv p π hπ (AbelianProPQuotient.mk p G x) =
      TopologicalAbelianization.mk Q (π x) := rfl

/-- Compatible original homomorphisms induce compatible coefficient actions. -/
theorem maximalProPAbelianizationEquiv_natural
    (π : G →ₜ* Q) (hπ : IsMaximalProCQuotient (FiniteGroupClass.pGroup p) π.toMonoidHom)
    (a : G →ₜ* G) (b : Q →ₜ* Q) (hcomm : ∀ x, π (a x) = b (π x))
    (z : AbelianProPQuotient p G) :
    maximalProPAbelianizationEquiv p π hπ (AbelianProPQuotient.map p a z) =
      TopologicalAbelianization.map b (maximalProPAbelianizationEquiv p π hπ z) := by
  obtain ⟨x, rfl⟩ := AbelianProPQuotient.surjective_mk p G z
  rw [AbelianProPQuotient.map_apply_mk, maximalProPAbelianizationEquiv_apply_mk,
    maximalProPAbelianizationEquiv_apply_mk, TopologicalAbelianization.map_apply_mk, hcomm]

end ProCGroups.Abelian
