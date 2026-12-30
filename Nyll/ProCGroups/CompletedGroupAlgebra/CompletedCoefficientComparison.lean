/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.CompletedPowerSeriesSurjectivity
public import Nyll.ProCGroups.CompletedGroupAlgebra.Basic.InClass.Topology
public import Nyll.ProCGroups.CompletedGroupAlgebra.InClassFunctoriality.GroupLike
public import Nyll.ProCGroups.CompletedGroupAlgebra.OpenFiniteQuotientTopology.FiniteQuotients

/-!
# Comparing the coefficient and group inverse limits

Reduction of p-adic coefficients compares the existing completed group algebra with the
actual bifiltered algebra used by the completed Fox coordinates.
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

open FoxDifferential ProCGroups ProCGroups.Completion ProCGroups.ProC

universe u

variable (p : ℕ) [Fact (Nat.Prime p)]
variable (H : Type u) [CommGroup H] [TopologicalSpace H] [IsTopologicalGroup H]

local notation "𝓒" => FiniteGroupClass.pGroup p
local notation "A" => ZCCompletedGroupAlgebra 𝓒 H
local notation "B" => CompletedGroupAlgebraInClass 𝓒 ℤ_[p] H

/-- Reduction of a p-adic coefficient at an actual pro-p integer index. -/
def padicCoefficientResidue (i : ProCIntegerIndex 𝓒) : ℤ_[p] →+* ZMod i.modulus :=
  (ProCGroups.Completion.proCIntegerProjRingHom (C := 𝓒) i).comp
    (proPIntegerPadicEquiv p).symm.toRingHom

/-- Reductions at all the actual coefficient indices commute with transition. -/
theorem padicCoefficientResidue_compatible
    {i j : ProCIntegerIndex 𝓒} (hij : i ≤ j) (a : ℤ_[p]) :
    modNCompletedCoeffMap (n := i.modulus) (m := j.modulus) hij
        (padicCoefficientResidue p j a) = padicCoefficientResidue p i a :=
  ProCGroups.Completion.proCIntegerProj_transition (C := 𝓒) hij ((proPIntegerPadicEquiv p).symm a)

/-- Reducing coefficients commutes with simultaneous refinement of both indices. -/
theorem padicGroupAlgebraResidue_compatible
    {i j : ZCCompletedGroupAlgebraIndex 𝓒 H} (hij : i ≤ j)
    (z : CompletedGroupAlgebraStageInClass 𝓒 ℤ_[p] H j.2) :
    zcCompletedGroupAlgebraTransition 𝓒 H hij
        (MonoidAlgebra.mapRingHom (CompletedGroupAlgebraQuotientInClass H 𝓒 j.2)
          (padicCoefficientResidue p j.1) z) =
      MonoidAlgebra.mapRingHom (CompletedGroupAlgebraQuotientInClass H 𝓒 i.2)
        (padicCoefficientResidue p i.1)
        (completedGroupAlgebraTransitionInClass 𝓒 ℤ_[p] H hij.2 z) := by
  classical
  induction z using MonoidAlgebra.induction with
  | zero => simp only [map_zero]
  | single_add q a z _ _ ih =>
    let f := MonoidAlgebra.mapRingHom
      (CompletedGroupAlgebraQuotientInClass H 𝓒 i.2) (padicCoefficientResidue p i.1)
    let g := MonoidAlgebra.mapRingHom
      (CompletedGroupAlgebraQuotientInClass H 𝓒 j.2) (padicCoefficientResidue p j.1)
    let qmap : CompletedGroupAlgebraQuotientInClass H 𝓒 j.2 →*
        CompletedGroupAlgebraQuotientInClass H 𝓒 i.2 :=
      OpenNormalSubgroupInClass.map (C := 𝓒) (G := H)
        (U := OrderDual.ofDual i.2) (V := OrderDual.ofDual j.2) hij.2
    have hs : zcCompletedGroupAlgebraTransition 𝓒 H hij (g (MonoidAlgebra.single q a)) =
        f (completedGroupAlgebraTransitionInClass 𝓒 ℤ_[p] H hij.2
          (MonoidAlgebra.single q a)) := by
      calc
        _ = zcCompletedGroupAlgebraTransition 𝓒 H hij
            (MonoidAlgebra.single q (padicCoefficientResidue p j.1 a)) :=
          congrArg (zcCompletedGroupAlgebraTransition 𝓒 H hij)
            (MonoidAlgebra.mapRingHom_single _ q a)
        _ = MonoidAlgebra.single (qmap q)
            (modNCompletedCoeffMap hij.1 (padicCoefficientResidue p j.1 a)) :=
          zcCompletedGroupAlgebraTransition_single 𝓒 H hij q _
        _ = MonoidAlgebra.single (qmap q) (padicCoefficientResidue p i.1 a) :=
          congrArg (MonoidAlgebra.single (qmap q))
            (padicCoefficientResidue_compatible p hij.1 a)
        _ = f (MonoidAlgebra.single (qmap q) a) :=
          (MonoidAlgebra.mapRingHom_single _ (qmap q) a).symm
        _ = _ := congrArg f
          (completedGroupAlgebraTransitionInClass_single (R := ℤ_[p]) (G := H)
            𝓒 hij.2 q a).symm
    rw [map_add, map_add, map_add, map_add]
    exact congrArg₂ (· + ·) hs ih

/-- The actual reduction map from p-adic coefficients to the bifiltered Fox algebra. -/
def completedPadicToZC : B →+* A where
  toFun z := ⟨fun i =>
    MonoidAlgebra.mapRingHom (CompletedGroupAlgebraQuotientInClass H 𝓒 i.2)
      (padicCoefficientResidue p i.1)
      (completedGroupAlgebraProjectionInClass 𝓒 ℤ_[p] H i.2 z), by
        intro i j hij
        rw [padicGroupAlgebraResidue_compatible,
          completedGroupAlgebraProjectionInClass_compatible]⟩
  map_zero' := by
    apply Subtype.ext
    funext i
    exact map_zero ((MonoidAlgebra.mapRingHom
      (CompletedGroupAlgebraQuotientInClass H 𝓒 i.2) (padicCoefficientResidue p i.1)).comp
      (completedGroupAlgebraProjectionInClass 𝓒 ℤ_[p] H i.2))
  map_one' := by
    apply Subtype.ext
    funext i
    exact map_one ((MonoidAlgebra.mapRingHom
      (CompletedGroupAlgebraQuotientInClass H 𝓒 i.2) (padicCoefficientResidue p i.1)).comp
      (completedGroupAlgebraProjectionInClass 𝓒 ℤ_[p] H i.2))
  map_add' z w := by
    apply Subtype.ext
    funext i
    exact map_add ((MonoidAlgebra.mapRingHom
      (CompletedGroupAlgebraQuotientInClass H 𝓒 i.2) (padicCoefficientResidue p i.1)).comp
      (completedGroupAlgebraProjectionInClass 𝓒 ℤ_[p] H i.2)) z w
  map_mul' z w := by
    apply Subtype.ext
    funext i
    exact map_mul ((MonoidAlgebra.mapRingHom
      (CompletedGroupAlgebraQuotientInClass H 𝓒 i.2) (padicCoefficientResidue p i.1)).comp
      (completedGroupAlgebraProjectionInClass 𝓒 ℤ_[p] H i.2)) z w

/-- The comparison is coefficient reduction at every finite coordinate. -/
@[simp] theorem completedPadicToZC_projection (i : ZCCompletedGroupAlgebraIndex 𝓒 H) (z : B) :
    zcCompletedGroupAlgebraProjection 𝓒 H i (completedPadicToZC p H z) =
      MonoidAlgebra.mapRingHom (CompletedGroupAlgebraQuotientInClass H 𝓒 i.2)
        (padicCoefficientResidue p i.1)
        (completedGroupAlgebraProjectionInClass 𝓒 ℤ_[p] H i.2 z) := rfl

/-- The coefficient reductions are continuous. -/
theorem continuous_padicCoefficientResidue (i : ProCIntegerIndex 𝓒) :
    Continuous (padicCoefficientResidue p i) :=
  (continuous_proCIntegerProj (C := 𝓒) i).comp
    (continuous_proPIntegerPadicEquiv_symm p)

/-- The comparison is continuous for the two existing inverse-limit topologies. -/
theorem continuous_completedPadicToZC : Continuous (completedPadicToZC p H) := by
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro i
  let Q := CompletedGroupAlgebraQuotientInClass H 𝓒 i.2
  let : Finite Q := finite_completedGroupAlgebraQuotientInClass H 𝓒 i.2
  let : TopologicalSpace (MonoidAlgebra ℤ_[p] Q) := finiteGroupAlgebraTopology ℤ_[p] Q
  have hd : @DiscreteTopology (MonoidAlgebra (ZMod i.1.modulus) Q)
      (finiteGroupAlgebraTopology (ZMod i.1.modulus) Q) :=
    finiteGroupAlgebraTopology_discrete_of_discrete_coeff (ZMod i.1.modulus) Q
  have hm := finiteGroupAlgebra_mapRangeRingHom_continuous (R := ℤ_[p])
    (ZMod i.1.modulus) Q (padicCoefficientResidue p i.1)
    (continuous_padicCoefficientResidue p i.1)
  change @Continuous (MonoidAlgebra ℤ_[p] Q) (MonoidAlgebra (ZMod i.1.modulus) Q)
    (finiteGroupAlgebraTopology ℤ_[p] Q) (finiteGroupAlgebraTopology (ZMod i.1.modulus) Q)
    (MonoidAlgebra.mapRingHom Q (padicCoefficientResidue p i.1)) at hm
  rw [hd.eq_bot] at hm
  exact hm.comp (continuous_completedGroupAlgebraProjectionInClass (R := ℤ_[p]) (G := H) 𝓒 i.2)

/-- All coefficient residues separate the existing p-adic completed group algebra. -/
theorem completedPadicToZC_injective : Function.Injective (completedPadicToZC p H) := by
  intro z w h
  apply completedGroupAlgebraInClass_ext (R := ℤ_[p]) (G := H) 𝓒
  intro U
  apply MonoidAlgebra.ext
  apply Finsupp.ext
  intro q
  apply (proPIntegerPadicEquiv p).symm.injective
  apply ProCIntegerLimitCarrier.ext
  intro i
  have hi := congrArg
    (fun a : A => (zcCompletedGroupAlgebraProjection 𝓒 H (i, U) a).coeff q) h
  simp only [completedPadicToZC_projection, MonoidAlgebra.coeff_mapRingHom] at hi
  exact hi

/-- The comparison preserves every actual group-like element. -/
@[simp] theorem completedPadicToZC_of (g : H) :
    completedPadicToZC p H (completedGroupAlgebraOfInClass 𝓒 ℤ_[p] H g) =
      zcGroupLike 𝓒 H g := by
  apply Subtype.ext
  funext i
  change zcCompletedGroupAlgebraProjection 𝓒 H i
      (completedPadicToZC p H (completedGroupAlgebraOfInClass 𝓒 ℤ_[p] H g)) =
    zcCompletedGroupAlgebraProjection 𝓒 H i (zcGroupLike 𝓒 H g)
  let q : CompletedGroupAlgebraQuotientInClass H 𝓒 i.2 :=
    openNormalSubgroupInClassProj (C := 𝓒) (G := H) i.2 g
  have hq : completedGroupAlgebraProjectionInClass 𝓒 ℤ_[p] H i.2
      (completedGroupAlgebraOfInClass 𝓒 ℤ_[p] H g) = MonoidAlgebra.single q 1 :=
    completedGroupAlgebraProjectionInClass_of (R := ℤ_[p]) (G := H) 𝓒 i.2 g
  rw [completedPadicToZC_projection, hq, MonoidAlgebra.mapRingHom_single, map_one]
  rfl

/-- The comparison preserves the actual p-adic coefficient maps. -/
@[simp] theorem completedPadicToZC_algebraMap (a : ℤ_[p]) :
    completedPadicToZC p H (algebraMap ℤ_[p] B a) =
      padicCompletedGroupAlgebraCoeff H p a := by
  apply Subtype.ext
  funext i
  change MonoidAlgebra.mapRingHom (CompletedGroupAlgebraQuotientInClass H 𝓒 i.2)
      (padicCoefficientResidue p i.1) (MonoidAlgebra.single 1 a) =
    MonoidAlgebra.single 1 (padicCoefficientResidue p i.1 a)
  exact MonoidAlgebra.mapRingHom_single _ 1 a

local instance : CompactSpace B := completedGroupAlgebraInClass_compactSpace (R := ℤ_[p]) (G := H) 𝓒

/-- Compactness and the finite-stage generation criterion prove surjectivity. -/
theorem completedPadicToZC_surjective : Function.Surjective (completedPadicToZC p H) := by
  have hc : IsClosed ((completedPadicToZC p H).range : Set A) :=
    (isCompact_range (continuous_completedPadicToZC p H)).isClosed
  have ht := zcCompletedGroupAlgebra_subring_eq_top p H (completedPadicToZC p H).range hc
    (fun g => ⟨completedGroupAlgebraOfInClass 𝓒 ℤ_[p] H g, completedPadicToZC_of p H g⟩)
  intro a
  have ha : a ∈ (completedPadicToZC p H).range := by
    rw [ht]
    exact Subring.mem_top a
  exact ha

/-- The two actual completed group-algebra rings agree, with no comparison hypothesis. -/
def completedPadicZCEquiv : B ≃+* A :=
  RingEquiv.ofBijective (completedPadicToZC p H)
    ⟨completedPadicToZC_injective p H, completedPadicToZC_surjective p H⟩

/-- The inverse comparison is continuous as well. -/
theorem continuous_completedPadicZCEquiv_symm :
    Continuous (completedPadicZCEquiv p H).symm := by
  let e := (completedPadicZCEquiv p H).toEquiv.toHomeomorphOfContinuousClosed
    (continuous_completedPadicToZC p H) (continuous_completedPadicToZC p H).isClosedMap
  exact e.continuous_invFun

end CompletedGroupAlgebra
