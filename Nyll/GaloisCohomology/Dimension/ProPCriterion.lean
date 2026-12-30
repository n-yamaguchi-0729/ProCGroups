/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.Dimension.FiniteCriterion
public import Nyll.GaloisCohomology.Topology.FinitePGroupCoefficientVanishing
public import Nyll.ProCGroups.FiniteGroups.StandardClasses
public import Nyll.ProCGroups.ProC.OpenNormalSubgroups.ProCGroup

/-!
# A single test module for pro-p groups

Every finite continuous action of a pro-p group has p-group image.
Consequently the trivial module of order p detects p-dimension.
-/

@[expose] public section

noncomputable section
universe u
open CategoryTheory TopRep AddCommGroup

namespace ContinuousCohomology

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

open ProCGroups ProCGroups.ProC ClassFieldTower.Cohomology

variable {p : ℕ} [Fact p.Prime]

omit [IsTopologicalGroup G] in
/-- The image of a finite discrete continuous action of a pro-p group is a p-group. -/
theorem isPGroup_action_range (hG : HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) G)
    (A : TopRep.{u} ℤ G) [Finite A] [DiscreteTopology A]
    (hA : Continuous (fun t : G × A ↦ A.ρ t.1 t.2)) :
    let _ : Module ℤ A := A.hV2
    IsPGroup p A.ρ.toRepresentation.asGroupHom.range := by
  let : Module ℤ A := A.hV2
  let f := A.ρ.toRepresentation.asGroupHom
  let U : OpenNormalSubgroup G :=
    ⟨⟨f.ker, isOpen_finiteCoefficientActionKernel ℤ G A hA⟩, inferInstanceAs f.ker.Normal⟩
  have hU := HasOpenNormalBasisInClass.quotient_mem (FiniteGroupClass.pGroup_formation p) hG U
  exact ((FiniteGroupClass.pGroup p).mem_of_mulEquiv
    (QuotientGroup.quotientKerEquivRange f) hU).2

variable [CompactSpace G]

/-- The trivial module of order p detects the p-dimension of a pro-p group. -/
theorem pDimension_le_iff_trivial_of_proP
    (hG : HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) G) (n : ℕ) :
    pDimension G p ≤ n ↔
      ∀ x : continuousCohomology (n + 1) (trivialIntegralZModPLifted p G), x = 0 := by
  have hp := Fact.out (p := p.Prime)
  let T := trivialIntegralZModPLifted p G
  have : DiscreteTopology T := inferInstanceAs (DiscreteTopology (ULift.{u} (ZMod p)))
  constructor
  · intro hd
    apply (pDimension_le_iff_succ hp n).mp hd T (show Continuous Prod.snd from continuous_snd)
    intro a
    apply ULift.ext
    change p • (show ULift.{u} (ZMod p) from a).down = 0
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  · intro h
    apply (pDimension_le_iff_finite hp n).mpr
    intro A _ _ hA he
    apply cohomology_eq_zero_of_continuousModuleComplex_isZero G
    exact continuousModuleHomology_isZero_of_pGroup_image G p (n + 1)
      (continuousModuleComplex_isZero_of_cohomology_eq_zero G T _ h)
      A hA he (isPGroup_action_range hG A hA)

end ContinuousCohomology
