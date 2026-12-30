/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Completion.ProCIntegerPrimePower
public import Nyll.GaloisCohomology.ProfiniteIntegers.PadicInverseLimit

/-!
# The actual pro-p coefficient ring is the p-adic integer ring

Prime-power projections construct the comparison. Cofinality proves injectivity; compactness
and the dense integer image prove surjectivity. This identifies the coefficients of the
completed Fox algebra, without assuming a comparison of the completed group algebra with
multivariate power series.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.Completion

universe u

variable (p : ℕ) [Fact (Nat.Prime p)]

/-- The prime-power projections form the compatible system required by the p-adic limit. -/
theorem proPIntegerProjection_compatible (n m : ℕ) (h : n ≤ m) :
    (ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ n))).comp
        (proCIntegerProjRingHom
          (C := (FiniteGroupClass.pGroup p : FiniteGroupClass.{u}))
          (ProCIntegerIndex.pGroupPower p m)) =
      proCIntegerProjRingHom (C := FiniteGroupClass.pGroup p)
        (ProCIntegerIndex.pGroupPower p n) := by
  ext x
  exact proCIntegerProj_transition (C := FiniteGroupClass.pGroup p)
    (i := ProCIntegerIndex.pGroupPower p n) (j := ProCIntegerIndex.pGroupPower p m)
    (pow_dvd_pow p h) x

/-- The canonical map from the actual pro-p integer limit to p-adic integers. -/
noncomputable def proPIntegerToPadic :
    ProCIntegerLimitCarrier (FiniteGroupClass.pGroup p : FiniteGroupClass.{u}) →+* ℤ_[p] :=
  PadicInt.lift (proPIntegerProjection_compatible p)

/-- The comparison preserves each prime-power residue. -/
@[simp] theorem proPIntegerToPadic_projection (n : ℕ)
    (x : ProCIntegerLimitCarrier (FiniteGroupClass.pGroup p : FiniteGroupClass.{u})) :
    PadicInt.toZModPow n (proPIntegerToPadic p x) =
      proCIntegerProj (FiniteGroupClass.pGroup p) (ProCIntegerIndex.pGroupPower p n) x :=
  congrArg (fun f => f x) (PadicInt.lift_spec (proPIntegerProjection_compatible p) n)

/-- Cofinality of prime-power moduli makes the comparison injective. -/
theorem proPIntegerToPadic_injective :
    Function.Injective (proPIntegerToPadic.{u} p) := by
  intro x y hxy
  apply ProCIntegerLimitCarrier.ext
  intro i
  obtain ⟨n, hn⟩ := ProCIntegerIndex.modulus_dvd_pow_of_mem_pGroup p i
  have h := congrArg (PadicInt.toZModPow n) hxy
  rw [proPIntegerToPadic_projection, proPIntegerToPadic_projection] at h
  rw [← proCIntegerProj_transition (C := FiniteGroupClass.pGroup p) (i := i)
      (j := ProCIntegerIndex.pGroupPower p n) hn x,
    ← proCIntegerProj_transition (C := FiniteGroupClass.pGroup p) (i := i)
      (j := ProCIntegerIndex.pGroupPower p n) hn y, h]

/-- Continuity follows from the finite residue projections. -/
theorem continuous_proPIntegerToPadic : Continuous (proPIntegerToPadic.{u} p) := by
  apply PadicInt.continuous_of_continuous_toZModPow
  intro n
  have hc := continuous_proCIntegerProj
    (C := (FiniteGroupClass.pGroup p : FiniteGroupClass.{u}))
    (ProCIntegerIndex.pGroupPower p n)
  change Continuous (fun x : ProCIntegerLimitCarrier
    (FiniteGroupClass.pGroup p : FiniteGroupClass.{u}) =>
    (proCIntegerProj (FiniteGroupClass.pGroup p)
      (ProCIntegerIndex.pGroupPower p n) x : ZMod (p ^ n))) at hc
  exact hc.congr (fun x => (proPIntegerToPadic_projection p n x).symm)

/-- The compact image contains the dense integer image and hence every p-adic integer. -/
theorem proPIntegerToPadic_surjective :
    Function.Surjective (proPIntegerToPadic.{u} p) := by
  have hdense : Dense (Set.range (proPIntegerToPadic.{u} p)) := by
    apply (PadicInt.denseRange_intCast (p := p)).mono
    rintro y ⟨n, rfl⟩
    exact ⟨n, map_intCast (proPIntegerToPadic.{u} p) n⟩
  have hclosed : IsClosed (Set.range (proPIntegerToPadic.{u} p)) :=
    (isCompact_range (continuous_proPIntegerToPadic.{u} p)).isClosed
  intro y
  have hy : y ∈ closure (Set.range (proPIntegerToPadic.{u} p)) := by
    rw [hdense.closure_eq]
    exact Set.mem_univ y
  rwa [hclosed.closure_eq] at hy

/-- The actual coefficient ring comparison, with no additional mathematical hypotheses. -/
noncomputable def proPIntegerPadicEquiv :
    ProCIntegerLimitCarrier (FiniteGroupClass.pGroup p : FiniteGroupClass.{u}) ≃+* ℤ_[p] :=
  RingEquiv.ofBijective (proPIntegerToPadic p)
    ⟨proPIntegerToPadic_injective p, proPIntegerToPadic_surjective p⟩

/-- The inverse ring comparison is continuous as well. -/
theorem continuous_proPIntegerPadicEquiv_symm :
    Continuous (proPIntegerPadicEquiv.{u} p).symm := by
  let e := (proPIntegerPadicEquiv.{u} p).toEquiv.toHomeomorphOfContinuousClosed
    (continuous_proPIntegerToPadic p) (continuous_proPIntegerToPadic p).isClosedMap
  exact e.continuous_invFun

end ProCGroups.Completion
