/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.SigmaMixedQuotient
public import Nyll.ProCGroups.Abelian.MetabelianMixedQuotient
public import Nyll.ProCGroups.Abelian.MixedAbelianProP
public import Nyll.ProCGroups.Abelian.TopologicalAbelianization
public import Nyll.ProCGroups.FiniteGroups.StandardClasses
public import Nyll.ProCGroups.ProC.InverseLimits.FiniteQuotients
public import Nyll.ProCGroups.ProC.MaximalQuotients.UniversalProperty
public import Nyll.ProCGroups.ProC.MaximalQuotients.ResidualQuotient
public import Nyll.ProCGroups.ProC.Subgroups.Closed
public import Nyll.ProCGroups.Topologies.QuotientMaps
public import Nyll.ProCGroups.Topologies.TopologicallyCharacteristicSubgroups

/-!
# Finite mixed quotients and two-stage descent

A finite group with abelian Sigma-primary commutator receives every continuous
map through the actual Sigma mixed quotient. Its first-stage subgroup is the
inverse image of that commutator, and the restricted map factors through the
actual maximal abelian pro-Sigma quotient of this subgroup.

For an epimorphism `f`, descent of the abelian first stage together with
injectivity on the abelian pro-Sigma quotient of that one subgroup implies
unique descent of the original finite map through the target mixed quotient.
All hypotheses concern explicit group maps; no assertion about geometric
specialization or identification of tame and etale groups is made here.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.Abelian.MixedAbelianProSigma

open ProC
open scoped IsMulCommutative

universe u

variable {G Q : Type u}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]

/-- The actual first-stage subgroup of a map to a metabelian group. -/
def finiteFirstStage (q : G →ₜ* Q) : Subgroup G :=
  (Subgroup.closedCommutator Q).comap q.toMonoidHom

/-- Restriction of the original map to its first-stage subgroup. -/
def finiteFirstStageMap (q : G →ₜ* Q) :
    finiteFirstStage q →ₜ* Subgroup.closedCommutator Q where
  toFun x := ⟨q x, x.property⟩
  map_one' := Subtype.ext q.map_one
  map_mul' x y := Subtype.ext (q.map_mul x y)
  continuous_toFun :=
    (q.continuous_toFun.comp continuous_subtype_val).subtype_mk _

omit [IsTopologicalGroup G] in
/-- The first-stage subgroup is closed, without any finite generation assumption. -/
theorem finiteFirstStage_isClosed (q : G →ₜ* Q) :
    IsClosed (finiteFirstStage q : Set G) :=
  (Subgroup.isClosed_closedCommutator Q).preimage q.continuous_toFun

/-- A first-stage subgroup of a compact group is compact. -/
instance finiteFirstStage_compactSpace [CompactSpace G] (q : G →ₜ* Q) :
    CompactSpace (finiteFirstStage q) :=
  (finiteFirstStage_isClosed q).isClosedEmbedding_subtypeVal.compactSpace

variable (sigma : Set ℕ) [CompactSpace G] [Finite Q] [DiscreteTopology Q]
  [IsMulCommutative (Subgroup.closedCommutator Q)]

/-- A finite target with abelian Sigma-primary commutator kills the actual mixed kernel. -/
theorem kernel_le_ker_finite (q : G →ₜ* Q)
    (hQ : FiniteGroupClass.sigmaGroup sigma (Subgroup.closedCommutator Q)) :
    kernel sigma G ≤ q.toMonoidHom.ker := by
  have : CompactSpace (Subgroup.closedCommutator G) :=
    (Subgroup.isClosed_closedCommutator G).isClosedEmbedding_subtypeVal.compactSpace
  have hQbasis : HasOpenNormalBasisInClass (FiniteGroupClass.sigmaGroup sigma)
      (Subgroup.closedCommutator Q) :=
    HasOpenNormalBasisInClass.of_finite_discrete
      (FiniteGroupClass.sigmaGroup_quotientClosed sigma) hQ
  let a := TopologicalAbelianization.lift (MixedAbelianProP.derivedMap q)
  have hkill := proCResidualCore_le_ker_of_continuousMonoidHom_to_proC
    (FiniteGroupClass.sigmaGroup_fullFormation sigma).hereditary a hQbasis
  rintro x ⟨d, hd, rfl⟩
  have heq : MixedAbelianProP.derivedMap q d = 1 := hkill hd
  exact congrArg Subtype.val heq

/-- The finite map descended to the original group's actual mixed quotient. -/
def finiteLift (q : G →ₜ* Q)
    (hQ : FiniteGroupClass.sigmaGroup sigma (Subgroup.closedCommutator Q)) :
    Quotient (G := G) sigma →ₜ* Q :=
  QuotientGroup.liftₜ (kernel sigma G) q (kernel_le_ker_finite sigma q hQ)

/-- The descended map retains the original representatives. -/
@[simp] theorem finiteLift_apply_mk (q : G →ₜ* Q)
    (hQ : FiniteGroupClass.sigmaGroup sigma (Subgroup.closedCommutator Q)) (g : G) :
    finiteLift sigma q hQ (QuotientGroup.mk' (kernel sigma G) g) = q g := rfl

/-- Restriction to the first stage descends through its actual abelian pro-Sigma quotient. -/
def finiteFirstStageLift (q : G →ₜ* Q)
    (hQ : FiniteGroupClass.sigmaGroup sigma (Subgroup.closedCommutator Q)) :
    (TopologicalAbelianization (finiteFirstStage q) ⧸
      proCResidualCore (FiniteGroupClass.sigmaGroup sigma)
        (TopologicalAbelianization (finiteFirstStage q))) →ₜ*
      Subgroup.closedCommutator Q :=
  lift_proCResidualCoreQuotient
    (FiniteGroupClass.sigmaGroup_fullFormation sigma).hereditary
    (TopologicalAbelianization.lift (finiteFirstStageMap q))
    (HasOpenNormalBasisInClass.of_finite_discrete
      (FiniteGroupClass.sigmaGroup_quotientClosed sigma) hQ)

/-- The first-stage factorization agrees with the original restricted map. -/
@[simp] theorem finiteFirstStageLift_apply_mk (q : G →ₜ* Q)
    (hQ : FiniteGroupClass.sigmaGroup sigma (Subgroup.closedCommutator Q))
    (g : finiteFirstStage q) :
    finiteFirstStageLift sigma q hQ
      (QuotientGroup.mk'
        (proCResidualCore (FiniteGroupClass.sigmaGroup sigma)
          (TopologicalAbelianization (finiteFirstStage q)))
        (TopologicalAbelianization.mk (finiteFirstStage q) g)) =
      finiteFirstStageMap q g := rfl

variable {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

/-- Abelian descent and residual injectivity on the actual first stage force descent
of the entire finite map. Only the single subgroup defined by `q` is tested. -/
theorem ker_le_ker_of_firstStage (f : G →ₜ* H) (q : G →ₜ* Q)
    (hQ : FiniteGroupClass.sigmaGroup sigma (Subgroup.closedCommutator Q))
    (hAb : (TopologicalAbelianization.map f).toMonoidHom.ker ≤
      (TopologicalAbelianization.map q).toMonoidHom.ker)
    (hstage : ∀ g : finiteFirstStage q, f g = 1 →
      TopologicalAbelianization.mk (finiteFirstStage q) g ∈
        proCResidualCore (FiniteGroupClass.sigmaGroup sigma)
          (TopologicalAbelianization (finiteFirstStage q))) :
    f.toMonoidHom.ker ≤ q.toMonoidHom.ker := by
  intro g hg
  have hab : TopologicalAbelianization.mk G g ∈
      (TopologicalAbelianization.map f).toMonoidHom.ker := by
    change TopologicalAbelianization.mk H (f g) = 1
    rw [show f g = 1 from hg, map_one]
  have hfirst : g ∈ finiteFirstStage q :=
    TopologicalAbelianization.mk_eq_one_iff.mp (hAb hab)
  let x : finiteFirstStage q := ⟨g, hfirst⟩
  have hx : QuotientGroup.mk'
      (proCResidualCore (FiniteGroupClass.sigmaGroup sigma)
        (TopologicalAbelianization (finiteFirstStage q)))
      (TopologicalAbelianization.mk (finiteFirstStage q) x) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (hstage x hg)
  have hkill := congrArg (finiteFirstStageLift sigma q hQ) hx
  rw [finiteFirstStageLift_apply_mk, map_one] at hkill
  exact congrArg Subtype.val hkill

variable [CompactSpace H] [T2Space H]

/-- The two-stage criterion constructs the unique finite quotient map out of the target
mixed quotient, with its equality on all original group representatives. -/
theorem existsUnique_finite_factor_of_firstStage
    (f : G →ₜ* H) (hf : Function.Surjective f) (q : G →ₜ* Q)
    (hQ : FiniteGroupClass.sigmaGroup sigma (Subgroup.closedCommutator Q))
    (hAb : (TopologicalAbelianization.map f).toMonoidHom.ker ≤
      (TopologicalAbelianization.map q).toMonoidHom.ker)
    (hstage : ∀ g : finiteFirstStage q, f g = 1 →
      TopologicalAbelianization.mk (finiteFirstStage q) g ∈
        proCResidualCore (FiniteGroupClass.sigmaGroup sigma)
          (TopologicalAbelianization (finiteFirstStage q))) :
    ∃! r : Quotient (G := H) sigma →ₜ* Q,
      ∀ g : G, r (QuotientGroup.mk' (kernel sigma H) (f g)) = q g := by
  have hker := ker_le_ker_of_firstStage sigma f q hQ hAb hstage
  let rAlg : H →* Q := f.toMonoidHom.liftOfSurjective hf ⟨q.toMonoidHom, hker⟩
  have hr (g : G) : rAlg (f g) = q g :=
    MonoidHom.liftOfRightInverse_comp_apply
      (f := f.toMonoidHom) (f_inv := Function.surjInv hf)
      (Function.rightInverse_surjInv hf) ⟨q.toMonoidHom, hker⟩ g
  have hcont : Continuous rAlg := by
    apply (Topology.IsQuotientMap.of_surjective_continuous
      hf f.continuous_toFun).continuous_iff.mpr
    convert q.continuous_toFun using 1
    funext g
    exact hr g
  let r : H →ₜ* Q := ⟨rAlg, hcont⟩
  refine ⟨finiteLift sigma r hQ, ?_, ?_⟩
  · intro g
    exact hr g
  · intro r' hr'
    apply ContinuousMonoidHom.ext
    intro a
    obtain ⟨h, rfl⟩ := QuotientGroup.mk'_surjective (kernel sigma H) a
    obtain ⟨g, rfl⟩ := hf h
    exact (hr' g).trans (hr g).symm

section FiniteCharacterization

variable [T2Space G] [TotallyDisconnectedSpace G]

omit [IsMulCommutative (Subgroup.closedCommutator Q)] [Finite Q] in
/-- A finite quotient killing the mixed kernel has abelian Sigma-primary commutator.
The derived map is obtained from the original epimorphism, not supplied separately. -/
theorem finite_derived_structure_of_kernel_le
    (q : G →ₜ* Q) (hq : Function.Surjective q)
    (hker : kernel sigma G ≤ q.toMonoidHom.ker) :
    IsMulCommutative (Subgroup.closedCommutator Q) ∧
      FiniteGroupClass.sigmaGroup sigma (Subgroup.closedCommutator Q) := by
  let D := Subgroup.closedCommutator G
  let A := TopologicalAbelianization D
  let R : Subgroup A := proCResidualCore (FiniteGroupClass.sigmaGroup sigma) A
  have : CompactSpace D :=
    (Subgroup.isClosed_closedCommutator G).isClosedEmbedding_subtypeVal.compactSpace
  have : TotallyDisconnectedSpace A :=
    totallyDisconnectedSpace_quotient_closedNormal
      (Subgroup.closedCommutator D) (Subgroup.isClosed_closedCommutator D)
  have hRclosed : IsClosed (R : Set A) := proCResidualCore_isClosed _ _
  have : IsClosed (R : Set A) := hRclosed
  have : TotallyDisconnectedSpace (A ⧸ R) :=
    totallyDisconnectedSpace_quotient_closedNormal R hRclosed
  let d : D →ₜ* Subgroup.closedCommutator Q := MixedAbelianProP.derivedMap q
  have hd : Function.Surjective d := derivedMap_surjective q hq
  have hcomm : Subgroup.closedCommutator D ≤ d.toMonoidHom.ker := by
    intro x hx
    apply Subtype.ext
    apply hker
    refine ⟨x, ?_, rfl⟩
    change TopologicalAbelianization.mk D x ∈ R
    rw [TopologicalAbelianization.mk_eq_one_iff.mpr hx]
    exact R.one_mem
  let a : A →ₜ* Subgroup.closedCommutator Q :=
    QuotientGroup.liftₜ (Subgroup.closedCommutator D) d hcomm
  have hresidual : R ≤ a.toMonoidHom.ker := by
    intro x hx
    obtain ⟨y, rfl⟩ := TopologicalAbelianization.surjective_mk D x
    apply Subtype.ext
    exact hker ⟨y, hx, rfl⟩
  let b : A ⧸ R →ₜ* Subgroup.closedCommutator Q :=
    QuotientGroup.liftₜ R a hresidual
  have hb : Function.Surjective b := by
    intro z
    obtain ⟨x, rfl⟩ := hd z
    exact ⟨QuotientGroup.mk' R (TopologicalAbelianization.mk D x), rfl⟩
  have hcommutative : IsMulCommutative (Subgroup.closedCommutator Q) := by
    have : IsMulCommutative (A ⧸ R) := IsMulCommutative.of_comm mul_comm
    exact hb.isMulCommutative
  have hRbasis : HasOpenNormalBasisInClass (FiniteGroupClass.sigmaGroup sigma) (A ⧸ R) :=
    proCResidualCoreQuotient_hasOpenNormalBasisInClass
      (FiniteGroupClass.sigmaGroup_formation sigma)
  have hQbasis := HasOpenNormalBasisInClass.of_surjective
    (FiniteGroupClass.sigmaGroup_formation sigma) hRbasis b hb
  obtain ⟨N, hN, hNC⟩ := hQbasis {1} (isOpen_discrete _) (by rfl)
  have hNbot : (N : Subgroup (Subgroup.closedCommutator Q)) = ⊥ :=
    (Subgroup.eq_bot_iff_forall _).mpr fun x hx => hN hx
  exact ⟨hcommutative, (FiniteGroupClass.sigmaGroup sigma).mem_of_mulEquiv
    ((QuotientGroup.quotientMulEquivOfEq hNbot).trans QuotientGroup.quotientBot) hNC⟩

omit [IsMulCommutative (Subgroup.closedCommutator Q)] in
/-- The finite quotients of the actual mixed group are exactly those with abelian
Sigma-primary commutator. The first abelian quotient has no prime restriction. -/
theorem kernel_le_ker_finite_iff (q : G →ₜ* Q) (hq : Function.Surjective q) :
    kernel sigma G ≤ q.toMonoidHom.ker ↔
      IsMulCommutative (Subgroup.closedCommutator Q) ∧
        FiniteGroupClass.sigmaGroup sigma (Subgroup.closedCommutator Q) := by
  constructor
  · exact finite_derived_structure_of_kernel_le sigma q hq
  · rintro ⟨hcomm, hQ⟩
    have : IsMulCommutative (Subgroup.closedCommutator Q) := hcomm
    exact kernel_le_ker_finite sigma q hQ

omit [IsMulCommutative (Subgroup.closedCommutator Q)] in
/-- For an actual finite mixed quotient, the two-stage descent criterion requires no
additional commutativity or prime-support assumptions on the finite target. -/
theorem existsUnique_finite_factor_of_mixed_kernel
    (f : G →ₜ* H) (hf : Function.Surjective f) (q : G →ₜ* Q)
    (hq : Function.Surjective q) (hker : kernel sigma G ≤ q.toMonoidHom.ker)
    (hAb : (TopologicalAbelianization.map f).toMonoidHom.ker ≤
      (TopologicalAbelianization.map q).toMonoidHom.ker)
    (hstage : ∀ g : finiteFirstStage q, f g = 1 →
      TopologicalAbelianization.mk (finiteFirstStage q) g ∈
        proCResidualCore (FiniteGroupClass.sigmaGroup sigma)
          (TopologicalAbelianization (finiteFirstStage q))) :
    ∃! r : Quotient (G := H) sigma →ₜ* Q,
      ∀ g : G, r (QuotientGroup.mk' (kernel sigma H) (f g)) = q g := by
  obtain ⟨hcomm, hQ⟩ := finite_derived_structure_of_kernel_le sigma q hq hker
  have : IsMulCommutative (Subgroup.closedCommutator Q) := hcomm
  exact existsUnique_finite_factor_of_firstStage sigma f hf q hQ hAb hstage

end FiniteCharacterization

end ProCGroups.Abelian.MixedAbelianProSigma
