/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProducts.Cartesian.Factors
public import Nyll.ProCGroups.FreeProducts.Malnormality.LiftingCriterion

/-!
# Free factors are malnormal

The extension assumption holds in particular for the pro-`p` and
profinite categories. The proof works for any binary universal
property with compact source on the selected side.
-/

@[expose] public section

namespace ProCGroups.FreeProducts.IsFreeProCProduct

open ProC

universe u

variable {C : FiniteGroupClass.{u}}
    {A B : Type u} [Group A] [Group B] [TopologicalSpace A] [TopologicalSpace B]
    {F : Type u} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    {i : A →ₜ* F} {j : B →ₜ* F} (hF : IsFreeProCProduct (C := C) i j)

include hF

/-- **Ribes–Zalesskii, Theorem 9.1.12.** The left factor in a
binary free product for an extension-closed formation is malnormal. -/
theorem isMalnormal_left [CompactSpace A] (hC : C.Formation) (he : C.ExtensionClosed) :
    IsMalnormal i.toMonoidHom.range := by
  refine isMalnormal_of_lifting_sections hC he hF.hasOpenNormalBasisInClass ?_
  intro K _ _ _ _ _ _ hK π s f hs hf
  let g := s.comp j
  refine ⟨hF.lift hK f g, ?_, hF.lift_left hK f g⟩
  apply hF.hom_ext hF.hasOpenNormalBasisInClass
  · ext a
    exact (congrArg π (DFunLike.congr_fun (hF.lift_left hK f g) a)).trans
      (DFunLike.congr_fun hf a)
  · ext b
    exact (congrArg π (DFunLike.congr_fun (hF.lift_right hK f g) b)).trans
      (DFunLike.congr_fun hs (j b))

/-- The corresponding result for the right factor. -/
theorem isMalnormal_right [CompactSpace B] (hC : C.Formation) (he : C.ExtensionClosed) :
    IsMalnormal j.toMonoidHom.range :=
  hF.swap.isMalnormal_left hC he

end ProCGroups.FreeProducts.IsFreeProCProduct
