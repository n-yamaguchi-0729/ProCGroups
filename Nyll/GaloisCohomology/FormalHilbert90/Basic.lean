/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.Topology.ContinuousRepresentationUniverseLift
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Topology.Instances.ZMod
public import Mathlib.RepresentationTheory.Homological.ContCohomology.Functoriality

/-!
# Orientations and formal Hilbert 90

A continuous p-adic orientation gives twisted finite coefficient representations.
Formal Hilbert 90 requires surjectivity on continuous first cohomology under reduction.
-/

@[expose] public section

noncomputable section

namespace AbFaithfulness

universe u

/-- A continuous ℓ-orientation of a topological group. -/
abbrev Orientation (ℓ : ℕ) [Fact ℓ.Prime]
    (G : Type u) [Group G] [TopologicalSpace G] :=
  G →ₜ* (PadicInt ℓ)ˣ

/-- The orientation restricted to a subgroup and reduced modulo `ℓ ^ n`.
This is a homomorphism into units, so it gives the prescribed coefficient
action without a separately postulated action. -/
def finiteOrientationUnits {ℓ : ℕ} [Fact ℓ.Prime]
    {G : Type u} [Group G] [TopologicalSpace G]
    (θ : Orientation ℓ G) (H : Subgroup G) (n : ℕ) :
    H →* (ZMod (ℓ ^ n))ˣ :=
  (Units.map (PadicInt.toZModPow n).toMonoidHom).comp
    (θ.toMonoidHom.comp H.subtype)

/-- The actual discrete `ℤ/ℓⁿℤ` coefficient representation for the
orientation, viewed as an integer module so reduction has a common base ring. -/
noncomputable def finiteOrientationTopRep {ℓ : ℕ} [Fact ℓ.Prime]
    {G : Type u} [Group G] [TopologicalSpace G]
    (θ : Orientation ℓ G) (H : Subgroup G) (n : ℕ) : TopRep.{u} ℤ H := by
  let : ContinuousSMul ℤ (ULift.{u} (ZMod (ℓ ^ n))) := ULift.continuousSMul
  letI : ContinuousConstSMul (ZMod (ℓ ^ n))ˣ (ULift.{u} (ZMod (ℓ ^ n))) :=
    ⟨fun _ => continuous_of_discreteTopology⟩
  let action : (ZMod (ℓ ^ n))ˣ →*
      ULift.{u} (ZMod (ℓ ^ n)) ≃L[ℤ] ULift.{u} (ZMod (ℓ ^ n)) :=
    ContinuousLinearEquiv.smulLeft
  let forgetEquiv :
      (ULift.{u} (ZMod (ℓ ^ n)) ≃L[ℤ] ULift.{u} (ZMod (ℓ ^ n))) →*
        (ULift.{u} (ZMod (ℓ ^ n)) →L[ℤ] ULift.{u} (ZMod (ℓ ^ n))) :=
    { toFun := fun e => e.toContinuousLinearMap
      map_one' := by ext x; rfl
      map_mul' := by intro _ _; ext x; rfl }
  exact TopRep.of <| ContRepresentation.ofMonoidHom
    (forgetEquiv.comp (action.comp (finiteOrientationUnits θ H n)))

/-- The twisted coefficient action evaluated on a residue class. -/
theorem finiteOrientationTopRep_action {ℓ : ℕ} [Fact ℓ.Prime]
    {G : Type u} [Group G] [TopologicalSpace G]
    (θ : Orientation ℓ G) (H : Subgroup G) (n : ℕ)
    (g : H) (a : ULift.{u} (ZMod (ℓ ^ n))) :
    (finiteOrientationTopRep θ H n).ρ g a =
      ULift.up (PadicInt.toZModPow n (θ (g : G) : PadicInt ℓ) * a.down) := rfl

/-- The natural reduction morphism between twisted coefficient objects. -/
noncomputable def finiteOrientationReduction {ℓ : ℕ} [Fact ℓ.Prime]
    {G : Type u} [Group G] [TopologicalSpace G]
    (θ : Orientation ℓ G) (H : Subgroup G) (n : ℕ) (hn : 1 ≤ n) :
    TopRep.res (ContinuousMonoidHom.id H) (finiteOrientationTopRep θ H n) ⟶
      finiteOrientationTopRep θ H 1 := by
  let : ContinuousSMul ℤ (ULift.{u} (ZMod (ℓ ^ n))) := ULift.continuousSMul
  let : ContinuousSMul ℤ (ULift.{u} (ZMod (ℓ ^ 1))) := ULift.continuousSMul
  let f : ZMod (ℓ ^ n) →L[ℤ] ZMod (ℓ ^ 1) :=
    { toLinearMap :=
        (ZMod.castHom (pow_dvd_pow ℓ hn) (ZMod (ℓ ^ 1))).toAddMonoidHom.toIntLinearMap
      cont := continuous_of_discreteTopology }
  let red : ULift.{u} (ZMod (ℓ ^ n)) →L[ℤ] ULift.{u} (ZMod (ℓ ^ 1)) :=
    (ContinuousLinearEquiv.ulift (R₁ := ℤ) (M₁ := ZMod (ℓ ^ 1))).symm.toContinuousLinearMap.comp
      (f.comp (ContinuousLinearEquiv.ulift (R₁ := ℤ)
        (M₁ := ZMod (ℓ ^ n))).toContinuousLinearMap)
  refine TopRep.ofHom
    { toContinuousLinearMap := red
      isIntertwining' := ?_ }
  intro h
  ext x
  change (ZMod.castHom (pow_dvd_pow ℓ hn) (ZMod (ℓ ^ 1)))
      ((finiteOrientationUnits θ H n h : ZMod (ℓ ^ n)) * x.down) =
    (finiteOrientationUnits θ H 1 h : ZMod (ℓ ^ 1)) *
      (ZMod.castHom (pow_dvd_pow ℓ hn) (ZMod (ℓ ^ 1)) x.down)
  rw [map_mul]
  congr 1
  exact congrArg (fun g : PadicInt ℓ →+* ZMod (ℓ ^ 1) =>
    g (θ (h : G) : PadicInt ℓ))
    (PadicInt.zmod_cast_comp_toZModPow 1 n hn)

/-- A continuous crossed homomorphism with coefficients in `ℤ/ℓⁿℤ`,
twisted by the restriction of an orientation. -/
structure FiniteCocycle {ℓ : ℕ} [Fact ℓ.Prime]
    {G : Type u} [Group G] [TopologicalSpace G]
    (θ : Orientation ℓ G) (H : Subgroup G) (n : ℕ) where
  /-- The cocycle values in the finite coefficient ring. -/
  toFun : H → ZMod (ℓ ^ n)
  /-- Continuity of the cocycle value function. -/
  continuous_toFun : Continuous toFun
  /-- The crossed-homomorphism identity for the reduced orientation action. -/
  cocycle : ∀ x y : H,
    toFun (x * y) = toFun x +
      PadicInt.toZModPow n (θ (x : G) : PadicInt ℓ) * toFun y

/-- A continuous crossed homomorphism with p-adic integer coefficients. -/
structure PadicCocycle {ℓ : ℕ} [Fact ℓ.Prime]
    {G : Type u} [Group G] [TopologicalSpace G]
    (θ : Orientation ℓ G) (H : Subgroup G) where
  /-- The cocycle values in the p-adic coefficient ring. -/
  toFun : H → PadicInt ℓ
  /-- Continuity of the cocycle value function. -/
  continuous_toFun : Continuous toFun
  /-- The crossed-homomorphism identity for the orientation action. -/
  cocycle : ∀ x y : H,
    toFun (x * y) = toFun x + (θ (x : G) : PadicInt ℓ) * toFun y

/-- Surjectivity of the actual mathlib map on continuous first cohomology
induced by reduction of the twisted coefficient representation. -/
def HasH1ReductionSurjective {ℓ : ℕ} [Fact ℓ.Prime]
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (θ : Orientation ℓ G) (H : Subgroup G) (n : ℕ) (hn : 1 ≤ n) : Prop :=
  Function.Surjective
    (ContinuousCohomology.map.{0,u} (ContinuousMonoidHom.id H)
      (finiteOrientationReduction θ H n hn) 1).hom

/-- Formal Hilbert 90 at every open subgroup, for the given orientation. -/
def FormalHilbert90 {ℓ : ℕ} [Fact ℓ.Prime]
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (θ : Orientation ℓ G) : Prop :=
  ∀ H : OpenSubgroup G, ∀ n : ℕ, ∀ hn : 1 ≤ n,
    HasH1ReductionSurjective θ (H : Subgroup G) n hn

/-- Surjectivity of cohomology reduction on open normal subgroups containing `D`. -/
def RelativeFormalHilbert90 {ℓ : ℕ} [Fact ℓ.Prime]
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (D : Subgroup G) (θ : Orientation ℓ G) : Prop :=
  ∀ N : OpenNormalSubgroup G, D ≤ (N : Subgroup G) →
    ∀ n : ℕ, ∀ hn : 1 ≤ n,
      HasH1ReductionSurjective θ (N : Subgroup G) n hn

end AbFaithfulness
