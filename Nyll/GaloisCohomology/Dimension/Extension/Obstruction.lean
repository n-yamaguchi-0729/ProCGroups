/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.Dimension.Extension.ConnectingBijection

/-! # Obstructions to lifting invariants in degree one -/

@[expose] public section

noncomputable section
universe u
open CategoryTheory TopRep AddCommGroup

namespace ContinuousCohomology

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

variable [LocallyCompactSpace G] (S : ShortComplex (TopRep.{u} ℤ G))
  (hS : (S.map (continuousModuleComplexFunctor G)).ShortExact)

private theorem inverse_apply {X Y : TopModuleCat.{u} ℤ} (e : X ≅ Y) (x : X) :
    e.inv (e.hom x) = x :=
  ConcreteCategory.congr_hom e.hom_inv_id x

private theorem forward_apply {X Y : TopModuleCat.{u} ℤ} (e : X ≅ Y) (y : Y) :
    e.hom (e.inv y) = y :=
  ConcreteCategory.congr_hom e.inv_hom_id y

/-- Obstruction to lifting a fixed vector, as a class in first cohomology. -/
def fixedConnecting : S.X₃.invariants →+ continuousCohomology 1 S.X₁ :=
  let underlyingAddHom {X Y : TopModuleCat.{u} ℤ} (f : X ⟶ Y) : X →+ Y :=
    f.hom.toLinearMap.toAddMonoidHom
  (discreteCoefficientConnecting S hS 0).comp
    (underlyingAddHom (zeroIso S.X₃).inv)

/-- A fixed vector lifts to a fixed vector exactly when its obstruction vanishes. -/
theorem fixedConnecting_eq_zero_iff (x : S.X₃.invariants) :
    fixedConnecting S hS x = 0 ↔ ∃ y : S.X₂.invariants, (invariantsFunctor ℤ G).map S.g y = x := by
  let e := zeroIso S.X₃
  have hn (z : continuousCohomology 0 S.X₂) :
      e.hom (map (ContinuousMonoidHom.id G) S.g 0 z) =
        (invariantsFunctor ℤ G).map S.g ((zeroIso S.X₂).hom z) :=
    ConcreteCategory.congr_hom (zeroIso_hom_naturality S.X₂ S.X₃ S.g) z
  constructor
  · intro h
    obtain ⟨z, hz⟩ := exists_continuousCohomology_preimage_of_connecting_eq_zero
      S hS 0 (e.inv x) h
    exact ⟨(zeroIso S.X₂).hom z, (hn z).symm.trans
      ((congrArg e.hom hz).trans (forward_apply e x))⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨z, rfl⟩ := (ConcreteCategory.bijective_of_isIso (zeroIso S.X₂).hom).surjective y
    change discreteCoefficientConnecting S hS 0
      (e.inv ((invariantsFunctor ℤ G).map S.g ((zeroIso S.X₂).hom z))) = 0
    rw [← hn, inverse_apply]
    exact discreteCoefficientConnecting_map_eq_zero S hS 0 z

end ContinuousCohomology
