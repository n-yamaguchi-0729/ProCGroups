/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Homology.Opposite
public import Mathlib.CategoryTheory.Abelian.Ext
public import Mathlib.CategoryTheory.Abelian.LeftDerived
public import Mathlib.CategoryTheory.Abelian.Projective.Resolution
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Basic

/-!
# The actual projective-resolution comparison for group cohomology

The linear Yoneda map induces a natural comparison of left derived functors.
For group cohomology, we compute the comparison with Abelian Ext on cycles.
The sign in degree n comes from extending the Yoneda complex to integer degrees.
This works for arbitrary groups and is used by the cyclic and Shapiro comparisons.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite

namespace ClassFieldTower.Cohomology

universe u

variable {R G : Type u} [CommRing R] [Group G]

/-- The contravariant cochain map induced by a map of projective resolutions. -/
def resolutionLinearYonedaMap
    {X X' : Rep R G} {f : X ⟶ X'}
    (P : ProjectiveResolution X) (P' : ProjectiveResolution X')
    (phi : ProjectiveResolution.Hom P P' f) (A : Rep R G) :
    P'.complex.linearYonedaObj R A ⟶ P.complex.linearYonedaObj R A :=
  (HomologicalComplex.unopFunctor
      (ModuleCat.{u} R) (ComplexShape.down ℕ)).map
    (((((linearYoneda R (Rep R G)).obj A).rightOp.mapHomologicalComplex
      (ComplexShape.down ℕ)).map phi.hom).op)

@[simp]
theorem resolutionLinearYonedaMap_f
    {X X' : Rep R G} {f : X ⟶ X'}
    (P : ProjectiveResolution X) (P' : ProjectiveResolution X')
    (phi : ProjectiveResolution.Hom P P' f) (A : Rep R G) (n : ℕ) :
    (resolutionLinearYonedaMap P P' phi A).f n =
      ModuleCat.ofHom (Linear.leftComp R A (phi.hom.f n)) := rfl

/-- Naturality of the left derived Yoneda comparison, with its two factors explicit. -/
theorem resolution_isoExt_hom_naturality
    {X X' : Rep R G} {f : X ⟶ X'}
    (P : ProjectiveResolution X) (P' : ProjectiveResolution X')
    (phi : ProjectiveResolution.Hom P P' f) (A : Rep R G) (i : ℕ) :
    let F := ((linearYoneda R (Rep R G)).obj A).rightOp
    let comparison {Y : Rep R G} (Q : ProjectiveResolution Y) :=
      (Q.isoLeftDerivedObj F i).inv.unop ≫
        (HomologicalComplex.homologyUnop
          ((F.mapHomologicalComplex (ComplexShape.down ℕ)).obj Q.complex) i).inv
    ((F.leftDerived i).map f).unop ≫ comparison P =
      comparison P' ≫ HomologicalComplex.homologyMap
        (resolutionLinearYonedaMap P P' phi A) i := by
  intro F comparison
  let T := F.mapHomologicalComplex (ComplexShape.down ℕ)
  let e := HomologicalComplex.homologyUnop (T.obj P.complex) i
  let e' := HomologicalComplex.homologyUnop (T.obj P'.complex) i
  let ψ := resolutionLinearYonedaMap P P' phi A
  have h : ((F.leftDerived i).map f).unop ≫ (P.isoLeftDerivedObj F i).inv.unop =
      (P'.isoLeftDerivedObj F i).inv.unop ≫
        (HomologicalComplex.homologyMap (T.map phi.hom) i).unop := by
    simpa only [unop_comp] using! congrArg Quiver.Hom.unop
      (ProjectiveResolution.isoLeftDerivedObj_inv_naturality f P P' phi.hom
        phi.hom_f_zero_comp_π_f_zero F i)
  have he : e'.hom ≫ (HomologicalComplex.homologyMap (T.map phi.hom) i).unop =
      HomologicalComplex.homologyMap ψ i ≫ e.hom :=
    congrArg Quiver.Hom.unop (HomologicalComplex.homologyOp_hom_naturality ψ i)
  change _ ≫ (P.isoLeftDerivedObj F i).inv.unop ≫ e.inv =
    ((P'.isoLeftDerivedObj F i).inv.unop ≫ e'.inv) ≫ HomologicalComplex.homologyMap ψ i
  rw [← Category.assoc, h, Category.assoc, Category.assoc]
  congr 1
  rw [← cancel_epi e'.hom, ← Category.assoc, he, Category.assoc, Iso.hom_inv_id,
    Category.comp_id, Iso.hom_inv_id_assoc]

open HomologicalComplex CochainComplex.HomComplex

private theorem extendLinearYonedaObjIso_f
    {X : Rep R G} (P : ProjectiveResolution X) (A : Rep R G) (n : ℕ) :
    ((P.complex.linearYonedaObj R A).extendXIso ComplexShape.embeddingUpNat
      (i := n) (i' := (n : ℤ)) rfl).inv ≫
      (P.complex.extendLinearYonedaObjIso R A).hom.f (n : ℤ) =
    (P.complex.linearYonedaObjXIso R A n n).hom := by
  simp only [ChainComplex.extendLinearYonedaObjIso, Iso.trans_hom, Functor.mapIso_hom,
    asIso_hom, HomologicalComplex.comp_f, ιStupidTrunc_f,
    ιStupidTruncf'_eq _ ComplexShape.embeddingUpNat (i := n) (i' := (n : ℤ)) rfl,
    ComplexShape.Embedding.extendFunctor_map,
    extendMap_f _ ComplexShape.embeddingUpNat (i := n) (i' := (n : ℤ)) rfl,
    Category.assoc, Iso.inv_hom_id_assoc]
  rfl

-- The sign depends only on the degree, so it is the same for both resolutions.
private theorem comparison_inv_on_cycles
    {X : Rep R G} (P : ProjectiveResolution X) (A : Rep R G) (n : ℕ)
    (x : (P.complex.linearYonedaObj R A).cycles n)
    (f : P.complex.X n ⟶ A)
    (hx : (P.complex.linearYonedaObj R A).iCycles n x = f)
    (hf : P.complex.d (n + 1) n ≫ f = 0) :
    (P.extIsoHomologyLinearYonedaObj (R := R) A n).inv
        ((P.complex.linearYonedaObj R A).homologyπ n x) =
      (((n : ℤ) * (n + 1)) / 2).negOnePow • P.extMk f (n + 1) rfl hf := by
  let K := P.complex.linearYonedaObj R A
  let e := P.complex.extendLinearYonedaObjIso R A
  let D := linearLeftHomologyData R (P.complex.extend ComplexShape.embeddingDownNat)
    ((CochainComplex.singleFunctor (Rep R G) 0).obj A) (n : ℤ)
  let c := (K.extendCyclesIso ComplexShape.embeddingUpNat (j := n) rfl).inv ≫
    cyclesMap e.hom (n : ℤ) ≫ D.cyclesIso.hom
  have hπ : K.homologyπ n ≫ (P.complex.linearYonedaObjHomologyIso R A n n).hom =
      c ≫ D.π := by
    change K.homologyπ n ≫ (K.extendHomologyIso ComplexShape.embeddingUpNat
      (j := n) rfl).inv ≫ homologyMap e.hom (n : ℤ) ≫ D.homologyIso.hom = _
    erw [homologyπ_extendHomologyIso_inv_assoc,
      homologyπ_naturality_assoc e.hom]
    simp only [c, Category.assoc]
    congr 2
    exact D.homologyπ_comp_homologyIso_hom
  have hi : c ≫ D.i = K.iCycles n ≫ (P.complex.linearYonedaObjXIso R A n n).hom := by
    dsimp only [c]
    rw [Category.assoc, Category.assoc, D.cyclesIso_hom_comp_i]
    change _ ≫ cyclesMap e.hom _ ≫ iCycles _ _ = _
    rw [cyclesMap_i, extendCyclesIso_inv_iCycles_assoc]
    exact congrArg (fun t => K.iCycles n ≫ t) (extendLinearYonedaObjIso_f P A n)
  have hcx := ConcreteCategory.congr_hom hi x
  simp only [ModuleCat.comp_apply] at hcx
  apply P.extAddEquivCohomologyClass.injective
  rw [Units.smul_def, map_zsmul]
  change P.extAddEquivCohomologyClass (P.extAddEquivCohomologyClass.symm
    ((K.homologyπ n ≫ (P.complex.linearYonedaObjHomologyIso R A n n).hom) x)) =
    (↑(((n : ℤ) * (n + 1)) / 2).negOnePow : ℤ) •
      P.extEquivCohomologyClass (P.extMk f (n + 1) rfl hf)
  refine (P.extAddEquivCohomologyClass.apply_symm_apply _).trans ?_
  rw [hπ, ProjectiveResolution.extEquivCohomologyClass_extMk]
  let z : Cocycle P.cochainComplex ((CochainComplex.singleFunctor (Rep R G) 0).obj A)
      (n : ℤ) := c x
  change CohomologyClass.mk z = _
  refine Eq.trans ?_ (map_zsmul (CohomologyClass.mkAddMonoidHom _ _ _) _ _)
  apply congrArg CohomologyClass.mk
  apply Cocycle.ext
  change K.iCycles n x = f at hx
  rw [hx] at hcx
  exact hcx.trans (P.complex.linearYonedaObjXIso_hom_apply R A (-n) n n f rfl (by lia))

/-- A lift of the identity intertwines the comparisons for two projective resolutions. -/
theorem groupCohomologyIso_hom_naturality
    (P P' : ProjectiveResolution (Rep.trivial R G R))
    (phi : ProjectiveResolution.Hom P P' (𝟙 _))
    (A : Rep R G) (i : ℕ) :
    (groupCohomologyIso A i P).hom =
      (groupCohomologyIso A i P').hom ≫
        HomologicalComplex.homologyMap
          (resolutionLinearYonedaMap P P' phi A) i := by
  let φ := resolutionLinearYonedaMap P P' phi A
  have h : homologyMap φ i ≫ (P.extIsoHomologyLinearYonedaObj (R := R) A i).inv =
      (P'.extIsoHomologyLinearYonedaObj (R := R) A i).inv := by
    rw [← cancel_epi ((P'.complex.linearYonedaObj R A).homologyπ i),
      homologyπ_naturality_assoc]
    apply ConcreteCategory.hom_ext
    intro x
    simp only [ConcreteCategory.comp_apply]
    let f := (P'.complex.linearYonedaObj R A).iCycles i x
    have hf : P'.complex.d (i + 1) i ≫ f = 0 :=
      ConcreteCategory.congr_hom ((P'.complex.linearYonedaObj R A).iCycles_d i (i + 1)) x
    have hx : (P.complex.linearYonedaObj R A).iCycles i (cyclesMap φ i x) =
        phi.hom.f i ≫ f := ConcreteCategory.congr_hom (cyclesMap_i φ i) x
    rw [comparison_inv_on_cycles P' A i x f rfl hf,
      comparison_inv_on_cycles P A i _ _ hx (by rw [← phi.hom.comm_assoc, hf, comp_zero])]
    have he := ProjectiveResolution.mk₀_comp_extMk f _ rfl hf phi
    simp only [Abelian.Ext.mk₀_id_comp] at he
    rw [he]
  dsimp only [groupCohomologyIso, Iso.trans_hom]
  rw [← cancel_mono (P.extIsoHomologyLinearYonedaObj (R := R) A i).inv]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, φ] at h ⊢
  rw [h, Iso.hom_inv_id, Category.comp_id]

/-- The existing comparison with the bar resolution is its actual cochain homology map. -/
theorem groupCohomologyIso_bar_hom_eq_homologyMap
    (A : Rep R G) (n : ℕ) :
    (groupCohomologyIso A n (Rep.barResolution R G)).hom =
      HomologicalComplex.homologyMap
        (groupCohomology.inhomogeneousCochainsIso A).hom n := by
  let e := Rep.barResolution.extIso R G A n
  let q := isoOfQuasiIsoAt
    (HomotopyEquiv.ofIso
      (groupCohomology.inhomogeneousCochainsIso A)).hom n
  change (q.hom ≫ e.inv) ≫ e.hom = _
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact isoOfQuasiIsoAt_hom _ _

end ClassFieldTower.Cohomology
