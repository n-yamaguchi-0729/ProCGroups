/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteStepSolvableQuotients.ActualMetabelianAbelianization
public import Nyll.ProCGroups.Abelian.TopologicalAbelianizationKernel

/-!
# The original abelianization of a metabelian quotient

The actual metabelian projection has kernel in the original closed commutator. The existing
abelianization kernel theorem therefore makes its induced map an equivalence. Every
equivalence of the actual metabelian quotients induces an equivalence of the original
abelianizations, with the original projection formula proved here.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.FiniteStepSolvableQuotients

open ProCGroups.Abelian

universe u v

variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable [CompactSpace G]

/-- The original metabelian quotient preserves the original topological abelianization. -/
noncomputable def metabelianAbelianizationEquiv :
    TopologicalAbelianization G ≃ₜ* TopologicalAbelianization (MaxSolvQuot G 2) := by
  let q := continuousToMaxSolvQuot G 2
  have hq : Function.Surjective q := continuousToMaxSolvQuot_surjective G 2
  have hker : q.toMonoidHom.ker ≤ Subgroup.closedCommutator G := by
    intro x hx
    change continuousToMaxSolvQuot G 2 x = 1 at hx
    change x ∈ topDerivedTop G 1
    exact topDerivedTop_antitone (by decide : 1 ≤ 2)
      (continuousToMaxSolvQuot_eq_one_iff.mp hx)
  let f := TopologicalAbelianization.map q
  exact ContinuousMulEquiv.ofBijectiveCompactToT2 f.toMonoidHom f.continuous
    ⟨(TopologicalAbelianization.injective_map_iff_ker_le_closedCommutator q hq).mpr hker,
      TopologicalAbelianization.surjective_map_of_surjective q hq⟩

/-- The equivalence sends each original representative to its actual metabelian representative. -/
theorem metabelianAbelianizationEquiv_apply_mk (g : G) :
    metabelianAbelianizationEquiv G (TopologicalAbelianization.mk G g) =
      TopologicalAbelianization.mk _ (toMaxSolvQuot G 2 g) := rfl

/-- The intrinsic metabelian abelian projection is inverse to the original comparison. -/
theorem metabelianAbelianizationEquiv_projection (x : MaxSolvQuot G 2) :
    metabelianAbelianizationEquiv G (metabelianAbelianProjection G x) =
      TopologicalAbelianization.mk _ x := by
  obtain ⟨g, rfl⟩ := continuousToMaxSolvQuot_surjective G 2 x
  rfl

variable {G}
variable {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
variable [CompactSpace H]

/-- An actual metabelian equivalence induces an equivalence of the original abelianizations. -/
noncomputable def metabelianInducedAbelianEquiv
    (e : MaxSolvQuot G 2 ≃ₜ* MaxSolvQuot H 2) :
    TopologicalAbelianization G ≃ₜ* TopologicalAbelianization H :=
  ((metabelianAbelianizationEquiv G).trans (TopologicalAbelianization.congr e)).trans
    (metabelianAbelianizationEquiv H).symm

/-- The induced abelian equivalence commutes with the actual metabelian projections. -/
theorem metabelianInducedAbelianEquiv_projection
    (e : MaxSolvQuot G 2 ≃ₜ* MaxSolvQuot H 2) (x : MaxSolvQuot G 2) :
    metabelianInducedAbelianEquiv e (metabelianAbelianProjection G x) =
      metabelianAbelianProjection H (e x) := by
  apply (metabelianAbelianizationEquiv H).injective
  change metabelianAbelianizationEquiv H
      ((metabelianAbelianizationEquiv H).symm
        (TopologicalAbelianization.congr e
          (metabelianAbelianizationEquiv G (metabelianAbelianProjection G x)))) = _
  rw [ContinuousMulEquiv.apply_symm_apply,
    metabelianAbelianizationEquiv_projection, TopologicalAbelianization.congr_apply_mk,
    metabelianAbelianizationEquiv_projection]

end ProCGroups.FiniteStepSolvableQuotients
