/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.Topology.ContinuousModuleExactness
import Mathlib.Algebra.Homology.HomologySequenceLemmas

/-!
# Naturality of the connecting map in continuous cohomology

Transport naturality of the connecting morphism along the homology
comparison for continuous cochains. Only exactness on the level of
cochain complexes is needed.
-/

@[expose] public section

noncomputable section
universe u
open CategoryTheory TopRep

namespace ContinuousCohomology

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G]

/-- A morphism of coefficient sequences induces a commutative square
for the associated cohomological connecting maps. -/
theorem discreteCoefficientConnecting_naturality {S T : ShortComplex (TopRep.{u} ℤ G)}
    (φ : S ⟶ T)
    (hS : (S.map (continuousModuleComplexFunctor G)).ShortExact)
    (hT : (T.map (continuousModuleComplexFunctor G)).ShortExact)
    (i : ℕ) (x : continuousCohomology i S.X₃) :
    map (ContinuousMonoidHom.id G) φ.τ₁ (i + 1) (discreteCoefficientConnecting S hS i x) =
      discreteCoefficientConnecting T hT i (map (ContinuousMonoidHom.id G) φ.τ₃ i x) := by
  let F := continuousModuleComplexFunctor G
  let e := continuousModuleHomologyIso G S.X₃ i
  let e' := continuousModuleHomologyIso G T.X₃ i
  let a := continuousModuleHomologyIso G T.X₁ (i + 1)
  let u := HomologicalComplex.homologyMap (F.map φ.τ₃) i
  let v := HomologicalComplex.homologyMap (F.map φ.τ₁) (i + 1)
  have he : e'.hom (u (e.inv x)) = map (ContinuousMonoidHom.id G) φ.τ₃ i x :=
    (continuousModuleHomologyIso_map_apply φ.τ₃ i (e.inv x)).trans
      (congrArg (map (ContinuousMonoidHom.id G) φ.τ₃ i) (Iso.inv_hom_id_apply e x))
  have hn : v (hS.δ i (i + 1) rfl (e.inv x)) = hT.δ i (i + 1) rfl (u (e.inv x)) :=
    ConcreteCategory.congr_hom (HomologicalComplex.HomologySequence.δ_naturality
      (F.mapShortComplex.map φ) hS hT i (i + 1) rfl) (e.inv x)
  refine (continuousModuleHomologyIso_map_apply φ.τ₁ (i + 1)
    (hS.δ i (i + 1) rfl (e.inv x))).symm.trans ((congrArg a.hom hn).trans ?_)
  rw [← he]
  change a.hom (hT.δ i (i + 1) rfl (u (e.inv x))) =
    a.hom (hT.δ i (i + 1) rfl (e'.inv (e'.hom (u (e.inv x)))))
  rw [Iso.hom_inv_id_apply]

end ContinuousCohomology
