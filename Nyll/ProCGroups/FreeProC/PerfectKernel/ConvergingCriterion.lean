/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.PerfectKernel.Comparison
public import Nyll.ProCGroups.FreeProC.PerfectKernel.CoverTest
public import Nyll.ProCGroups.FreeProC.Converging.FreeCovers

/-!
# Testing abelian extension closure on a single infinite basis
-/

@[expose] public section

noncomputable section

namespace ProCGroups.FreeProC

open FiniteGroupClass Generation ProC

universe u

variable {C : FiniteGroupClass.{u}} (hC : C.Variety) (X : Type u)

/-- Natural comparison from the extension-closed envelope on a
free group with generators indexed by `X` converging to one. -/
def extensionComparison :
    freeOnSet hC.compositionClass_fullFormation.melnikovFormation.formation X →ₜ*
      freeOnSet (variety_formation hC C.isomClosed) X :=
  (freeOnSet_isFree hC.compositionClass_fullFormation.melnikovFormation.formation X).changeFormation
    (fun h ↦ hC.mem_compositionClass h) (freeOnSet_isFree (variety_formation hC C.isomClosed) X)

/-- The comparison kernel is the residual core. -/
theorem ker_extensionComparison :
    (extensionComparison hC X).toMonoidHom.ker =
      proCResidualCore C
        (freeOnSet hC.compositionClass_fullFormation.melnikovFormation.formation X) :=
  (freeOnSet_isFree hC.compositionClass_fullFormation.melnikovFormation.formation
    X).ker_changeFormation
    (variety_formation hC C.isomClosed) _ _

/-- The perfectness test for free groups of finite rank. -/
theorem perfect_ker_extensionComparison_finite_iff :
    (∀ Y : Type u, [Finite Y] →
      Subgroup.closedCommutator (extensionComparison hC Y).toMonoidHom.ker = ⊤) ↔
      C.AbelianKernelExtensionClosed := by
  constructor
  · intro h
    apply (abelianKernelExtensionClosed_iff_exists_cover hC).mpr
    intro Q _ _ _ _ hQ
    let hF := hC.compositionClass_fullFormation.melnikovFormation.formation
    have hG := HasOpenNormalBasisInClass.of_finite_discrete hF.quotientClosed hQ
    obtain ⟨Y, f, hf⟩ := exists_free_cover hF hG
    refine ⟨(freeOnSet hF Y).obj, f, hf, ?_⟩
    have hp := h Y
    rw [ker_extensionComparison] at hp
    exact hp
  · intro hA Y _
    rw [ker_extensionComparison]
    exact closedCommutator_proCResidualCore_eq_top hC hA (freeOnSet _ _).property

/-- One infinite basis suffices. Every finite group in the
extension-closed envelope is a quotient of this single free group. -/
theorem perfect_ker_extensionComparison_iff [Infinite X] :
    Subgroup.closedCommutator (extensionComparison hC X).toMonoidHom.ker = ⊤ ↔
      C.AbelianKernelExtensionClosed := by
  rw [ker_extensionComparison]
  refine ⟨?_, fun hA ↦ closedCommutator_proCResidualCore_eq_top hC hA
    (freeOnSet _ _).property⟩
  intro h
  apply (abelianKernelExtensionClosed_iff_exists_cover hC).mpr
  intro Q _ _ _ _ hQ
  let hF := hC.compositionClass_fullFormation.melnikovFormation.formation
  have hG := HasOpenNormalBasisInClass.of_finite_discrete hF.quotientClosed hQ
  obtain ⟨Y, hy⟩ := exists_generatorsConvergingToOne (G := Q)
  have hle : Cardinal.mk Y ≤ Cardinal.mk X :=
    Cardinal.mk_le_aleph0.trans (Cardinal.aleph0_le_mk X)
  obtain ⟨f, hf⟩ := (exists_surjective_iff_generators hF hG X).mpr ⟨Y, hy, hle⟩
  exact ⟨(freeOnSet hF X).obj, f, hf, h⟩

end ProCGroups.FreeProC
