/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.ResidualQuotients.ChangeOfFormation

/-!
# Canonical maps to smaller formations and their kernels
-/

@[expose] public section

noncomputable section

namespace ProCGroups.FreeProC.IsEpimorphicallyPointedFreeProCGroupOn

open FiniteGroupClass Generation ProC

universe u

variable {C : FiniteGroupClass.{u}} {X : Type u} [TopologicalSpace X] {x₀ : X}
    {F : Type u} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    {ι : X → F} (hι : IsEpimorphicallyPointedFreeProCGroupOn (C := C) X x₀ F ι)

variable {D : FiniteGroupClass.{u}} (hD : D.Formation)
    (hDC : ∀ {Q : Type u} [Group Q], D Q → C Q)

attribute [local instance] proCResidualCore_isClosed residualQuotient_totallyDisconnectedSpace

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    {κ : X → G} (hκ : IsEpimorphicallyPointedFreeProCGroupOn (C := D) X x₀ G κ)

/-- The continuous epimorphism on pointed free groups induced by
inclusion of finite group classes. -/
def changeFormation : F →ₜ* G :=
  hι.lift (hκ.hasOpenNormalBasisInClass.mono hDC) κ hκ.continuous_ι hκ.map_base
    hκ.generates_range

/-- On the marking, change of formation simply retains the letter. -/
@[simp]
theorem changeFormation_apply (x : X) :
    hι.changeFormation hDC hκ (ι x) = κ x :=
  hι.lift_apply _ _ _ _ _ x

/-- The comparison map is surjective. -/
theorem changeFormation_surjective : Function.Surjective (hι.changeFormation hDC hκ) :=
  hι.lift_surjective _ _ _ _ _

/-- Changing formation twice is equivalent to a single comparison. -/
theorem changeFormation_comp {E : FiniteGroupClass.{u}}
    (hED : ∀ {Q : Type u} [Group Q], E Q → D Q)
    {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace H] [T2Space H] [TotallyDisconnectedSpace H] {ν : X → H}
    (hν : IsEpimorphicallyPointedFreeProCGroupOn (C := E) X x₀ H ν) :
    (hκ.changeFormation hED hν).comp (hι.changeFormation hDC hκ) =
      hι.changeFormation (fun h ↦ hDC (hED h)) hν := by
  apply hι.hom_ext
  intro x
  rw [ContinuousMonoidHom.comp_toFun, changeFormation_apply, changeFormation_apply,
    changeFormation_apply]

/-- The canonical comparison is the residual quotient followed by
the marked isomorphism. -/
theorem residualQuotientEquiv_mk (g : F) :
    hι.residualQuotientEquiv hD hDC hκ (QuotientGroup.mk' _ g) =
      hι.changeFormation hDC hκ g := by
  let e := hι.residualQuotientEquiv hD hDC hκ
  let a : F ⧸ proCResidualCore D F →ₜ* G := ⟨e.toMulEquiv.toMonoidHom, e.continuous⟩
  have he : a.comp (ContinuousMonoidHom.quotientMk _) = hι.changeFormation hDC hκ :=
    hι.hom_ext fun x ↦ (hι.residualQuotientEquiv_apply hD hDC hκ x).trans
      (hι.changeFormation_apply hDC hκ x).symm
  exact DFunLike.congr_fun he g

include hD in
/-- The kernel of the canonical comparison is precisely the smaller
formation's residual core. -/
theorem ker_changeFormation :
    (hι.changeFormation hDC hκ).toMonoidHom.ker = proCResidualCore D F := by
  let e := hι.residualQuotientEquiv hD hDC hκ
  ext g
  change hι.changeFormation hDC hκ g = 1 ↔ _
  rw [← hι.residualQuotientEquiv_mk hD hDC hκ g, ← map_one e, e.injective.eq_iff]
  exact QuotientGroup.eq_one_iff g

end ProCGroups.FreeProC.IsEpimorphicallyPointedFreeProCGroupOn
