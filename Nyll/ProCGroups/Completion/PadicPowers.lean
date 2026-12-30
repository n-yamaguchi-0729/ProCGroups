/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.ProfiniteIntegers.PadicInverseLimit
public import Nyll.ProCGroups.FiniteGroups.StandardClasses
public import Nyll.ProCGroups.ProC.InverseLimits.ContinuousExtensions
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Group.TypeTags.Hom

/-!
# Continuous p-adic powers in an actual pro-p group

Every finite image of an element is killed by a power of p. The resulting maps from finite
cyclic groups extend uniquely to p-adic integer exponents. The construction applies to the
actual profinite group, without choosing a presentation.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.Completion

open ProCGroups.ProC

universe u

variable (p : ℕ) [Fact (Nat.Prime p)]

/-- An element killed by p^n defines a homomorphism from the corresponding cyclic group. -/
noncomputable def finiteCyclicPower
    {H : Type u} [Group H] (g : H) (n : ℕ) (hg : g ^ p ^ n = 1) :
    Multiplicative (ZMod (p ^ n)) →* H :=
  (ZMod.lift (p ^ n) ⟨(zpowersHom H g).toAdditiveRight, by
    change Additive.ofMul (g ^ ((p ^ n : ℕ) : ℤ)) = 0
    rw [zpow_natCast]
    exact congrArg Additive.ofMul hg⟩).toMultiplicativeLeft

omit [Fact (Nat.Prime p)] in
/-- The cyclic quotient homomorphism agrees with integer powers. -/
theorem finiteCyclicPower_int
    {H : Type u} [Group H] (g : H) (n : ℕ) (hg : g ^ p ^ n = 1) (m : ℤ) :
    finiteCyclicPower p g n hg (Multiplicative.ofAdd (m : ZMod (p ^ n))) = g ^ m := by
  unfold finiteCyclicPower
  change Additive.toMul (ZMod.lift (p ^ n) _ (m : ZMod (p ^ n))) = g ^ m
  rw [ZMod.lift_coe]
  rfl

/-- Reduction of p-adic exponents defines powers in a finite cyclic image. -/
noncomputable def finitePadicPower
    {H : Type u} [Group H] [TopologicalSpace H] [DiscreteTopology H]
    (g : H) (n : ℕ) (hg : g ^ p ^ n = 1) : Multiplicative ℤ_[p] →ₜ* H where
  toMonoidHom := (finiteCyclicPower p g n hg).comp
    (PadicInt.toZModPow n).toAddMonoidHom.toMultiplicative
  continuous_toFun :=
    (show Continuous (finiteCyclicPower p g n hg) from continuous_of_discreteTopology).comp
      (continuous_ofAdd.comp ((PadicInt.continuous_toZModPow n).comp continuous_toAdd))

/-- Finite p-adic powers extend integer powers. -/
theorem finitePadicPower_int
    {H : Type u} [Group H] [TopologicalSpace H] [DiscreteTopology H]
    (g : H) (n : ℕ) (hg : g ^ p ^ n = 1) (m : ℤ) :
    finitePadicPower p g n hg (Multiplicative.ofAdd (m : ℤ_[p])) = g ^ m := by
  change finiteCyclicPower p g n hg
    (Multiplicative.ofAdd (PadicInt.toZModPow n (m : ℤ_[p]))) = g ^ m
  rw [map_intCast]
  exact finiteCyclicPower_int p g n hg m

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
variable (hG : HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) G)

include hG in
/-- Finite quotient extensions give a unique continuous p-adic power homomorphism. -/
theorem existsUnique_padicPowerHom (g : G) :
    ∃! f : Multiplicative ℤ_[p] →ₜ* G,
      ∀ m : ℤ, f (Multiplicative.ofAdd (m : ℤ_[p])) = g ^ m := by
  let A := Multiplicative ℤ_[p]
  let up : A →ₜ* ULift.{u} A :=
    { toMonoidHom := (MulEquiv.ulift : ULift.{u} A ≃* A).symm.toMonoidHom
      continuous_toFun := continuous_uliftUp }
  let down : ULift.{u} A →ₜ* A :=
    { toMonoidHom := MulEquiv.ulift.toMonoidHom
      continuous_toFun := continuous_uliftDown }
  have hext := existsUnique_continuousExtension_of_finiteQuotients
    (C := (FiniteGroupClass.pGroup p : FiniteGroupClass.{u}))
    (fun m : ℤ => up (Multiplicative.ofAdd (m : ℤ_[p])))
    (hasOpenNormalBasisInClassAcrossUniverses_iff.mpr hG)
    (fun m : ℤ => g ^ m) (by
      intro H _ _ _ _ hH q
      obtain ⟨n, hn⟩ := hH.2 (q g)
      let a := finitePadicPower p (q g) n hn
      refine ⟨a.comp down, ?_, ?_⟩
      · intro m
        exact (finitePadicPower_int p (q g) n hn m).trans (map_zpow q g m).symm
      · intro f hf
        apply DFunLike.ext
        have heq : (fun z : ℤ_[p] => f (up (Multiplicative.ofAdd z))) =
            (fun z : ℤ_[p] => a (Multiplicative.ofAdd z)) :=
          (PadicInt.denseRange_intCast (p := p)).equalizer
            ((f.comp up).continuous.comp continuous_ofAdd)
            (a.continuous.comp continuous_ofAdd) (by
              funext m
              exact (hf m).trans ((map_zpow q g m).trans
                (finitePadicPower_int p (q g) n hn m).symm))
        intro z
        exact congrFun heq z.down.toAdd)
  obtain ⟨f, hf, huniq⟩ := hext
  refine ⟨f.comp up, hf, ?_⟩
  intro a ha
  have heq : a.comp down = f := huniq (a.comp down) ha
  ext z
  exact DFunLike.congr_fun heq (up z)

/-- P-adic powers as a continuous homomorphism from additive p-adic integers. -/
noncomputable def padicPowerHom (g : G) : Multiplicative ℤ_[p] →ₜ* G :=
  Classical.choose (ExistsUnique.exists (existsUnique_padicPowerHom p hG g))

/-- Integer p-adic exponents recover the original group powers. -/
theorem padicPowerHom_int (g : G) (m : ℤ) :
    padicPowerHom p hG g (Multiplicative.ofAdd (m : ℤ_[p])) = g ^ m :=
  Classical.choose_spec (ExistsUnique.exists (existsUnique_padicPowerHom p hG g)) m

/-- The exponent one returns the original element. -/
theorem padicPowerHom_one (g : G) :
    padicPowerHom p hG g (Multiplicative.ofAdd (1 : ℤ_[p])) = g := by
  simpa only [Int.cast_one, zpow_one] using padicPowerHom_int p hG g 1

/-- Continuous homomorphisms commute with p-adic powers. -/
theorem map_padicPowerHom
    {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace H] [T2Space H] [TotallyDisconnectedSpace H]
    (hH : HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) H)
    (f : G →ₜ* H) (g : G) (a : ℤ_[p]) :
    f (padicPowerHom p hG g (Multiplicative.ofAdd a)) =
      padicPowerHom p hH (f g) (Multiplicative.ofAdd a) := by
  have heq : f.comp (padicPowerHom p hG g) = padicPowerHom p hH (f g) :=
    (existsUnique_padicPowerHom p hH (f g)).unique
      (fun m => by
        change f (padicPowerHom p hG g (Multiplicative.ofAdd (m : ℤ_[p]))) = _
        rw [padicPowerHom_int, map_zpow])
      (padicPowerHom_int p hH (f g))
  exact DFunLike.congr_fun heq (Multiplicative.ofAdd a)

/-- Multiplying exponents agrees with iterating the actual continuous power maps. -/
theorem padicPowerHom_mul (g : G) (a b : ℤ_[p]) :
    padicPowerHom p hG (padicPowerHom p hG g (Multiplicative.ofAdd a))
        (Multiplicative.ofAdd b) =
      padicPowerHom p hG g (Multiplicative.ofAdd (a * b)) := by
  have heq : (fun z : ℤ_[p] =>
      padicPowerHom p hG (padicPowerHom p hG g (Multiplicative.ofAdd a))
        (Multiplicative.ofAdd z)) =
      (fun z : ℤ_[p] => padicPowerHom p hG g (Multiplicative.ofAdd (a * z))) := by
    apply (PadicInt.denseRange_intCast (p := p)).equalizer
      ((padicPowerHom p hG _).continuous.comp continuous_ofAdd)
      ((padicPowerHom p hG g).continuous.comp (continuous_ofAdd.comp
        (continuous_const.mul continuous_id)))
    funext m
    change padicPowerHom p hG (padicPowerHom p hG g (Multiplicative.ofAdd a))
      (Multiplicative.ofAdd (m : ℤ_[p])) =
        padicPowerHom p hG g (Multiplicative.ofAdd (a * (m : ℤ_[p])))
    rw [padicPowerHom_int, ← map_zpow]
    congr 1
    apply Multiplicative.ext
    change m • a = a * (m : ℤ_[p])
    rw [zsmul_eq_mul, mul_comm]
  exact congrFun heq b

end ProCGroups.Completion
