/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.PerfectKernel.Comparison
public import Nyll.ProCGroups.FreeProC.PerfectKernel.CoverTest
public import Nyll.ProCGroups.FreeProC.Pointed.UniversalProperty

/-!
# The perfect kernel criterion for a variety

For necessity, use the finite group itself, pointed at one, as the
generating space. This avoids a lifting theorem for a prescribed
number of generators.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.FreeProC

open FiniteGroupClass Generation ProC

universe u

variable {C : FiniteGroupClass.{u}} (hC : C.Variety)

namespace Space

variable {X : Type u} [TopologicalSpace X] (x₀ : X)

/-- The natural map on the pointed free group from the extension-closed
envelope to the original variety. -/
def extensionComparison :
    groupOn hC.compositionClass_fullFormation.melnikovFormation.formation {x₀} →ₜ*
      groupOn (variety_formation hC C.isomClosed) {x₀} :=
  (pointedFree hC.compositionClass_fullFormation.melnikovFormation.formation x₀).changeFormation
    (fun h ↦ hC.mem_compositionClass h) (pointedFree (variety_formation hC C.isomClosed) x₀)

/-- This map is a continuous epimorphism. -/
theorem extensionComparison_surjective : Function.Surjective (extensionComparison hC x₀) :=
  (pointedFree hC.compositionClass_fullFormation.melnikovFormation.formation
    x₀).changeFormation_surjective _ _

/-- The kernel of the natural comparison is the residual core. -/
theorem ker_extensionComparison :
    (extensionComparison hC x₀).toMonoidHom.ker =
      proCResidualCore C
        (groupOn hC.compositionClass_fullFormation.melnikovFormation.formation {x₀}) :=
  (pointedFree hC.compositionClass_fullFormation.melnikovFormation.formation x₀).ker_changeFormation
    (variety_formation hC C.isomClosed) _ _

/-- It suffices to test the comparison on finite discrete pointed spaces. -/
theorem perfect_ker_extensionComparison_finite_iff :
    (∀ (Y : Type u) [Finite Y] [TopologicalSpace Y] [DiscreteTopology Y] (y₀ : Y),
      Subgroup.closedCommutator (extensionComparison hC y₀).toMonoidHom.ker = ⊤) ↔
      C.AbelianKernelExtensionClosed := by
  constructor
  · intro h
    apply (abelianKernelExtensionClosed_iff_exists_cover hC).mpr
    intro Q _ _ _ _ hQ
    let hF := hC.compositionClass_fullFormation.melnikovFormation.formation
    have hι := pointedFree hF (1 : Q)
    have hG := HasOpenNormalBasisInClass.of_finite_discrete hF.quotientClosed hQ
    have hg : TopologicallyGenerates (Set.range (id : Q → Q)) := by
      apply top_unique
      intro x _
      exact Subgroup.le_topologicalClosure _ (Subgroup.subset_closure ⟨x, rfl⟩)
    refine ⟨(groupOn hF {(1 : Q)}).obj, _, hι.lift_surjective hG id continuous_id rfl hg, ?_⟩
    have hp := h Q 1
    rw [ker_extensionComparison] at hp
    exact hp
  · intro hA Y _ _ _ y₀
    rw [ker_extensionComparison]
    exact closedCommutator_proCResidualCore_eq_top hC hA (groupOn _ _).property

/-- **Ribes–Zalesskii, Lemma 3.4.3.** The comparison kernel is
topologically perfect for every pointed profinite space exactly when
the variety is closed under extensions with abelian kernel. -/
theorem perfect_ker_extensionComparison_iff :
    (∀ (Y : Type u) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
      [TotallyDisconnectedSpace Y] (y₀ : Y),
      Subgroup.closedCommutator (extensionComparison hC y₀).toMonoidHom.ker = ⊤) ↔
      C.AbelianKernelExtensionClosed := by
  constructor
  · intro h
    exact (perfect_ker_extensionComparison_finite_iff hC).mp fun Y _ _ _ ↦ h Y
  · intro hA Y _ _ _ _ y₀
    rw [ker_extensionComparison]
    exact closedCommutator_proCResidualCore_eq_top hC hA (groupOn _ _).property

end Space

end ProCGroups.FreeProC
