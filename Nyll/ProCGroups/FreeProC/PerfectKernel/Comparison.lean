/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.PerfectKernel.PerfectResidual
public import Nyll.ProCGroups.FreeProC.ResidualQuotients.ConvergingComparison

/-!
# Perfect comparison kernels for arbitrary marked realizations
-/

@[expose] public section

namespace ProCGroups.FreeProC

open FiniteGroupClass Generation ProC

universe u

variable {C : FiniteGroupClass.{u}} (hC : C.Variety) {X : Type u}
    {F : Type u} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    {ι : X → F} {κ : X → G}

/-- For a pointed generating space, the comparison from the
extension-closed envelope has topologically perfect kernel. -/
theorem IsEpimorphicallyPointedFreeProCGroupOn.closedCommutator_ker_changeFormation
    [TopologicalSpace X] {x₀ : X}
    (hι : IsEpimorphicallyPointedFreeProCGroupOn (C := compositionClass C) X x₀ F ι)
    (hκ : IsEpimorphicallyPointedFreeProCGroupOn (C := C) X x₀ G κ)
    (hA : C.AbelianKernelExtensionClosed) :
    Subgroup.closedCommutator
      (hι.changeFormation (fun h ↦ hC.mem_compositionClass h) hκ).toMonoidHom.ker = ⊤ := by
  rw [hι.ker_changeFormation (variety_formation hC C.isomClosed)]
  exact closedCommutator_proCResidualCore_eq_top hC hA hι.hasOpenNormalBasisInClass

/-- For a family converging to one, the comparison from the
extension-closed envelope has topologically perfect kernel. -/
theorem IsEpimorphicallyFreeProCGroupOnConvergingSet.closedCommutator_ker_changeFormation
    (hι : IsEpimorphicallyFreeProCGroupOnConvergingSet (C := compositionClass C) X F ι)
    (hκ : IsEpimorphicallyFreeProCGroupOnConvergingSet (C := C) X G κ)
    (hA : C.AbelianKernelExtensionClosed) :
    Subgroup.closedCommutator
      (hι.changeFormation (fun h ↦ hC.mem_compositionClass h) hκ).toMonoidHom.ker = ⊤ := by
  rw [hι.ker_changeFormation (variety_formation hC C.isomClosed)]
  exact closedCommutator_proCResidualCore_eq_top hC hA hι.hasOpenNormalBasisInClass

end ProCGroups.FreeProC
