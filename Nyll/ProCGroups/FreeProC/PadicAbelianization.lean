/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Completion.PadicPowers
public import Nyll.ProCGroups.ProC.ProPOfFiniteEmbedding
public import Nyll.ProCGroups.FreeProC.Basic
public import Nyll.ProCGroups.Abelian.TopologicalAbelianization
public import Nyll.ProCGroups.ProC.Quotients.ClosedNormal
public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
public import Mathlib.Algebra.BigOperators.Pi

/-!
# P-adic coordinates for free pro-p abelianizations

Finite residues supply the pro-p target used by the free universal property. The comparison
uses actual continuous p-adic powers of the abelianized basis.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.FreeProC

open ProCGroups.ProC ProCGroups.Completion

universe u

variable (p : ℕ) [Fact (Nat.Prime p)]

local instance : TotallyDisconnectedSpace (ULift.{u} (Multiplicative ℤ_[p])) :=
  Homeomorph.ulift.isEmbedding.isTotallyDisconnected_range.mp
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)

/-- The finite residue map with carriers in an arbitrary common universe. -/
noncomputable def uliftPadicResidue (n : ℕ) :
    ULift.{u} (Multiplicative ℤ_[p]) →ₜ*
      ULift.{u} (Multiplicative (ZMod (p ^ n))) where
  toFun a := ULift.up (Multiplicative.ofAdd (PadicInt.toZModPow n a.down.toAdd))
  map_one' := by
    apply ULift.ext
    apply Multiplicative.ext
    exact map_zero (PadicInt.toZModPow n)
  map_mul' a b := by
    apply ULift.ext
    apply Multiplicative.ext
    exact map_add (PadicInt.toZModPow n) a.down.toAdd b.down.toAdd
  continuous_toFun := continuous_uliftUp.comp (continuous_ofAdd.comp
    ((PadicInt.continuous_toZModPow n).comp (continuous_toAdd.comp continuous_uliftDown)))

/-- The actual p-adic integers are a pro-p target in every carrier universe. -/
theorem hasPGroupOpenNormalBasis_uliftPadic :
    HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p)
      (ULift.{u} (Multiplicative ℤ_[p])) := by
  let : ∀ n : ULift.{u} ℕ, NeZero (p ^ n.down) :=
    fun n => ⟨pow_ne_zero n.down (Fact.out : Nat.Prime p).ne_zero⟩
  apply hasPGroupOpenNormalBasis_of_finiteCoordinates p
    (GrpCat.of (ULift.{u} (Multiplicative ℤ_[p]))) (ULift.{u} ℕ)
    (fun n => FiniteGrp.of (ULift.{u} (Multiplicative (ZMod (p ^ n.down)))))
    (fun n => (uliftPadicResidue.{u} p n.down).toMonoidHom)
  · intro n
    exact (IsLocallyConstant.iff_continuous (uliftPadicResidue.{u} p n.down)).mpr
      (uliftPadicResidue p n.down).continuous
  · intro x y h
    apply ULift.ext
    apply Multiplicative.ext
    apply PadicInt.ext_of_toZModPow.mp
    intro n
    exact congrArg (fun z : ULift.{u} (Multiplicative (ZMod (p ^ n))) => z.down.toAdd)
      (h (ULift.up n))
  · intro n z
    refine ⟨n.down, ?_⟩
    apply ULift.ext
    apply Multiplicative.ext
    change (p ^ n.down) • z.down.toAdd = 0
    rw [nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]

/-- Arbitrary products of actual p-adic integers are valid pro-p targets. -/
theorem hasPGroupOpenNormalBasis_padics (I : Type u) :
    HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p)
      (I → ULift.{u} (Multiplicative ℤ_[p])) :=
  HasOpenNormalBasisInClass.pi (FiniteGroupClass.pGroup_formation p)
    (fun _ => hasPGroupOpenNormalBasis_uliftPadic.{u} p)

/-- The standard coordinate vector, in multiplicative notation. -/
noncomputable def padicBasisVector {I : Type u} (i : I) :
    I → ULift.{u} (Multiplicative ℤ_[p]) := by
  classical
  exact Pi.mulSingle i (ULift.up (Multiplicative.ofAdd 1))

/-- Continuous maps from a finite p-adic product are determined by the standard basis. -/
theorem padicCoordinates_hom_ext {I : Type u} [Finite I]
    {A : Type u} [CommGroup A] [TopologicalSpace A] [T2Space A]
    (f g : (I → ULift.{u} (Multiplicative ℤ_[p])) →ₜ* A)
    (h : ∀ i, f (padicBasisVector p i) = g (padicBasisVector p i)) : f = g := by
  classical
  apply ContinuousMonoidHom.toMonoidHom_injective
  apply MonoidHom.functions_ext
  intro i a
  have heq : (fun z : ℤ_[p] => f (Pi.mulSingle i (ULift.up (Multiplicative.ofAdd z)))) =
      (fun z : ℤ_[p] => g (Pi.mulSingle i (ULift.up (Multiplicative.ofAdd z)))) := by
    apply (PadicInt.denseRange_intCast (p := p)).equalizer
      (f.continuous.comp ((continuous_mulSingle i).comp
        (continuous_uliftUp.comp continuous_ofAdd)))
      (g.continuous.comp ((continuous_mulSingle i).comp
        (continuous_uliftUp.comp continuous_ofAdd)))
    funext n
    have hn : (ULift.up (Multiplicative.ofAdd (n : ℤ_[p])) :
        ULift.{u} (Multiplicative ℤ_[p])) =
          (ULift.up (Multiplicative.ofAdd (1 : ℤ_[p]))) ^ n := by
      apply ULift.ext
      apply Multiplicative.ext
      change (n : ℤ_[p]) = n • (1 : ℤ_[p])
      rw [zsmul_eq_mul, mul_one]
    change f (Pi.mulSingle i (ULift.up (Multiplicative.ofAdd (n : ℤ_[p])))) =
      g (Pi.mulSingle i (ULift.up (Multiplicative.ofAdd (n : ℤ_[p]))))
    rw [hn, Pi.mulSingle_zpow, map_zpow, map_zpow]
    exact congrArg (fun x : A => x ^ n) (h i)
  exact congrFun heq a.down.toAdd

/-- A finite p-adic linear combination in an actual abelian pro-p group,
written multiplicatively. -/
noncomputable def padicLinearCombination {I : Type u} [Fintype I]
    {A : Type u} [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]
    [CompactSpace A] [T2Space A] [TotallyDisconnectedSpace A]
    (hA : HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) A) (v : I → A) :
    (I → ULift.{u} (Multiplicative ℤ_[p])) →ₜ* A where
  toFun a := ∏ i, padicPowerHom p hA (v i) (a i).down
  map_one' := by
    simp only [Pi.one_apply, ULift.one_down, map_one, Finset.prod_const_one]
  map_mul' a b := by
    simp only [Pi.mul_apply, ULift.mul_down, map_mul, Finset.prod_mul_distrib]
  continuous_toFun := continuous_finsetProd _ (fun i _ =>
    (padicPowerHom p hA (v i)).continuous.comp (continuous_uliftDown.comp (continuous_apply i)))

/-- A standard vector is sent to its designated basis element. -/
theorem padicLinearCombination_basis {I : Type u} [Fintype I]
    {A : Type u} [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]
    [CompactSpace A] [T2Space A] [TotallyDisconnectedSpace A]
    (hA : HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) A) (v : I → A) (i : I) :
    padicLinearCombination p hA v (padicBasisVector p i) = v i := by
  classical
  change (∏ j, padicPowerHom p hA (v j) ((Pi.mulSingle i
    (ULift.up (Multiplicative.ofAdd (1 : ℤ_[p]))) :
      I → ULift.{u} (Multiplicative ℤ_[p])) j).down) = v i
  rw [Finset.prod_eq_single i]
  · rw [Pi.mulSingle_eq_same]
    exact padicPowerHom_one p hA (v i)
  · intro j _ hji
    rw [Pi.mulSingle_eq_of_ne hji, ULift.one_down, map_one]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

open IsEpimorphicallyFreeProCGroupOnConvergingSet

variable (sourceData : EpimorphicallyFreeProCGroupOnConvergingSetData.{u, u}
  (FiniteGroupClass.pGroup p))
variable [Finite sourceData.basis]

/-- The free universal property gives all p-adic coordinates simultaneously. -/
noncomputable def freeProPPadicCoordinates :
    sourceData.carrier →ₜ* (sourceData.basis → ULift.{u} (Multiplicative ℤ_[p])) :=
  Classical.choose (ExistsUnique.exists
    (existsUnique_liftHom_of_convergesToOneAlongOpenSubgroups_of_finiteGroupClass
        (FiniteGroupClass.pGroup p) (FiniteGroupClass.pGroup_formation p).isomClosed
        (FiniteGroupClass.pGroup_subgroupClosed p)
        sourceData.isEpimorphicallyFree
        (hasPGroupOpenNormalBasis_padics p sourceData.basis) (padicBasisVector p)
        (FamilyConvergesToOneAlongOpenSubgroups.of_finite_domain (padicBasisVector p))))

/-- The constructed coordinates send every free generator to its standard vector. -/
theorem freeProPPadicCoordinates_basis (i : sourceData.basis) :
    freeProPPadicCoordinates p sourceData (sourceData.inclusion i) = padicBasisVector p i :=
  Classical.choose_spec (ExistsUnique.exists
    (existsUnique_liftHom_of_convergesToOneAlongOpenSubgroups_of_finiteGroupClass
        (FiniteGroupClass.pGroup p) (FiniteGroupClass.pGroup_formation p).isomClosed
        (FiniteGroupClass.pGroup_subgroupClosed p)
        sourceData.isEpimorphicallyFree
        (hasPGroupOpenNormalBasis_padics p sourceData.basis) (padicBasisVector p)
        (FamilyConvergesToOneAlongOpenSubgroups.of_finite_domain (padicBasisVector p)))) i

/-- The p-adic coordinates descend through the actual topological abelianization. -/
noncomputable def freeProPAbelianCoordinates :
    TopologicalAbelianization sourceData.carrier →ₜ*
      (sourceData.basis → ULift.{u} (Multiplicative ℤ_[p])) :=
  Abelian.TopologicalAbelianization.lift (freeProPPadicCoordinates p sourceData)

/-- The descended coordinate map has the prescribed values on the abelianized basis. -/
theorem freeProPAbelianCoordinates_basis (i : sourceData.basis) :
    freeProPAbelianCoordinates p sourceData
      (Abelian.TopologicalAbelianization.mk sourceData.carrier (sourceData.inclusion i)) =
        padicBasisVector p i :=
  freeProPPadicCoordinates_basis p sourceData i

/-- The actual abelianization is the finite product of p-adic integer groups,
with its specified free basis. -/
theorem exists_freeProPAbelianizationPadicEquiv :
    ∃ e : TopologicalAbelianization sourceData.carrier ≃ₜ*
        (sourceData.basis → ULift.{u} (Multiplicative ℤ_[p])),
      ∀ i, e (Abelian.TopologicalAbelianization.mk sourceData.carrier
        (sourceData.inclusion i)) = padicBasisVector p i := by
  classical
  let : Fintype sourceData.basis := Fintype.ofFinite sourceData.basis
  let : TotallyDisconnectedSpace (TopologicalAbelianization sourceData.carrier) :=
    ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
      (Subgroup.closedCommutator sourceData.carrier)
      (Subgroup.isClosed_closedCommutator sourceData.carrier)
  let mk := Abelian.TopologicalAbelianization.mkₜ sourceData.carrier
  have hA : HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p)
      (TopologicalAbelianization sourceData.carrier) :=
    HasOpenNormalBasisInClass.of_surjective (FiniteGroupClass.pGroup_formation p)
      sourceData.isEpimorphicallyFree.hasOpenNormalBasisInClass mk
      (Abelian.TopologicalAbelianization.surjective_mk sourceData.carrier)
  let f := freeProPAbelianCoordinates p sourceData
  let g := padicLinearCombination p hA (fun i => mk (sourceData.inclusion i))
  have hgf : g.comp f = ContinuousMonoidHom.id (TopologicalAbelianization sourceData.carrier) := by
    apply Abelian.TopologicalAbelianization.hom_ext
    have heq : (g.comp f).comp mk = mk := by
      apply Generation.continuousMonoidHom_ext_of_topologicallyGenerates
        sourceData.isEpimorphicallyFree.generates_range
      rintro x ⟨i, rfl⟩
      change g (freeProPAbelianCoordinates p sourceData (mk (sourceData.inclusion i))) = _
      calc
        g (freeProPAbelianCoordinates p sourceData (mk (sourceData.inclusion i))) =
            g (padicBasisVector p i) :=
          congrArg g (freeProPAbelianCoordinates_basis p sourceData i)
        _ = mk (sourceData.inclusion i) := padicLinearCombination_basis p hA _ i
    intro x
    exact DFunLike.congr_fun heq x
  have hfg : f.comp g = ContinuousMonoidHom.id
      (sourceData.basis → ULift.{u} (Multiplicative ℤ_[p])) := by
    apply padicCoordinates_hom_ext p
    intro i
    change f (padicLinearCombination p hA _ (padicBasisVector p i)) = padicBasisVector p i
    rw [padicLinearCombination_basis]
    exact freeProPAbelianCoordinates_basis p sourceData i
  let e := ProCGroups.ContinuousMulEquiv.ofHomInv f g
    (fun a => DFunLike.congr_fun hgf a) (fun a => DFunLike.congr_fun hfg a)
  exact ⟨e, freeProPAbelianCoordinates_basis p sourceData⟩

end ProCGroups.FreeProC
