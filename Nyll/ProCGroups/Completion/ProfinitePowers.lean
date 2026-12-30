/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Completion.ProCInteger
public import Nyll.ProCGroups.ProC.InverseLimits.ContinuousExtensions
public import Mathlib.Algebra.Group.TypeTags.Hom
public import Mathlib.GroupTheory.OrderOfElement

/-! # Continuous profinite powers -/

@[expose] public section

noncomputable section

namespace ProCGroups.Completion

open ProCGroups.ProC

universe u v

/-- The completed integers with every positive modulus. -/
abbrev ProfiniteInteger :=
  ProCIntegerLimitCarrier (FiniteGroupClass.allFinite : FiniteGroupClass.{0})

private def finiteOrderPower {H : Type u} [Group H] (g : H) (n : ℕ) (hg : g ^ n = 1) :
    Multiplicative (ZMod n) →* H :=
  (ZMod.lift n ⟨(zpowersHom H g).toAdditiveRight, by
    change Additive.ofMul (g ^ (n : ℤ)) = 0
    rw [zpow_natCast]
    exact congrArg Additive.ofMul hg⟩).toMultiplicativeLeft

private theorem finiteOrderPower_int {H : Type u} [Group H] (g : H)
    (n : ℕ) (hg : g ^ n = 1) (k : ℤ) :
    finiteOrderPower g n hg (Multiplicative.ofAdd (k : ZMod n)) = g ^ k := by
  unfold finiteOrderPower
  change Additive.toMul (ZMod.lift n _ (k : ZMod n)) = g ^ k
  rw [ZMod.lift_coe]
  rfl

private def finiteProfinitePower
    {H : Type u} [Group H] [TopologicalSpace H] [DiscreteTopology H] [Finite H] (g : H) :
    Multiplicative ProfiniteInteger →ₜ* H := by
  let i := ProCIntegerIndex.ofAllFiniteModulus (orderOf g) (orderOf_pos g)
  let e := finiteOrderPower g (orderOf g) (pow_orderOf_eq_one g)
  let q : ProfiniteInteger →+* ZMod (orderOf g) :=
    proCIntegerProjRingHom (C := FiniteGroupClass.allFinite) i
  have hq : Continuous q := continuous_proCIntegerProj (C := FiniteGroupClass.allFinite) i
  exact
    { toMonoidHom := e.comp q.toAddMonoidHom.toMultiplicative
      continuous_toFun := (show Continuous e from continuous_of_discreteTopology).comp
        (continuous_ofAdd.comp (hq.comp continuous_toAdd)) }

private theorem finiteProfinitePower_int
    {H : Type u} [Group H] [TopologicalSpace H] [DiscreteTopology H] [Finite H]
    (g : H) (m : ℤ) : finiteProfinitePower g (Multiplicative.ofAdd (m : ProfiniteInteger)) =
      g ^ m := by
  let i := ProCIntegerIndex.ofAllFiniteModulus (orderOf g) (orderOf_pos g)
  change finiteOrderPower g (orderOf g) (pow_orderOf_eq_one g)
    (Multiplicative.ofAdd
      (proCIntegerProjRingHom (C := FiniteGroupClass.allFinite) i (m : ProfiniteInteger))) = _
  rw [map_intCast]
  exact finiteOrderPower_int g (orderOf g) (pow_orderOf_eq_one g) m

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

/-- Integer powers extend uniquely and continuously to the actual profinite integers. -/
theorem existsUnique_profinitePowerHom (g : G) :
    ∃! f : Multiplicative ProfiniteInteger →ₜ* G,
      ∀ n : ℤ, f (Multiplicative.ofAdd (n : ProfiniteInteger)) = g ^ n := by
  let A := Multiplicative ProfiniteInteger
  let up : A →ₜ* ULift.{u} A :=
    { toMonoidHom := (MulEquiv.ulift : ULift.{u} A ≃* A).symm.toMonoidHom
      continuous_toFun := continuous_uliftUp }
  let down : ULift.{u} A →ₜ* A :=
    { toMonoidHom := MulEquiv.ulift.toMonoidHom
      continuous_toFun := continuous_uliftDown }
  have hG : HasOpenNormalBasisInClassAcrossUniverses (FiniteGroupClass.allFinite :
      FiniteGroupClass.{u}) G :=
    hasOpenNormalBasisInClassAcrossUniverses_iff.mpr hasOpenNormalBasisInClass_allFinite
  have hext := existsUnique_continuousExtension_of_finiteQuotients
    (fun n : ℤ => up (Multiplicative.ofAdd (n : ProfiniteInteger))) hG (fun n : ℤ => g ^ n) (by
      intro H _ _ _ _ _ q
      let a := finiteProfinitePower (q g)
      refine ⟨a.comp down, ?_, ?_⟩
      · intro n
        exact (finiteProfinitePower_int (q g) n).trans (map_zpow q g n).symm
      · intro f hf
        apply DFunLike.ext
        have h : (fun z : A => f (up z)) = a :=
          denseRange_multiplicativeIntToProCInteger_allFinite.equalizer
            (f.comp up).continuous a.continuous (by
              funext n
              exact (hf n.toAdd).trans ((map_zpow q g n.toAdd).trans
                (finiteProfinitePower_int (q g) n.toAdd).symm))
        intro z
        exact congrFun h z.down)
  obtain ⟨f, hf, huniq⟩ := hext
  refine ⟨f.comp up, hf, ?_⟩
  intro a ha
  have h : a.comp down = f := huniq (a.comp down) ha
  ext z
  exact DFunLike.congr_fun h (up z)

/-- Profinite powers as a continuous homomorphism from the additive completed integers. -/
def profinitePowerHom (g : G) : Multiplicative ProfiniteInteger →ₜ* G :=
  Classical.choose (ExistsUnique.exists (existsUnique_profinitePowerHom g))

/-- Integer exponents recover the ordinary group powers. -/
theorem profinitePowerHom_int (g : G) (n : ℤ) :
    profinitePowerHom g (Multiplicative.ofAdd (n : ProfiniteInteger)) = g ^ n :=
  Classical.choose_spec (ExistsUnique.exists (existsUnique_profinitePowerHom g)) n

/-- The exponent one gives the original element. -/
theorem profinitePowerHom_one (g : G) :
    profinitePowerHom g (Multiplicative.ofAdd (1 : ProfiniteInteger)) = g := by
  simpa only [Int.cast_one, zpow_one] using profinitePowerHom_int g 1

/-- Profinite powers commute with every continuous homomorphism of profinite groups. -/
theorem map_profinitePowerHom
    {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace H] [T2Space H] [TotallyDisconnectedSpace H]
    (f : G →ₜ* H) (g : G) (a : ProfiniteInteger) :
    f (profinitePowerHom g (Multiplicative.ofAdd a)) =
      profinitePowerHom (f g) (Multiplicative.ofAdd a) := by
  have h : f.comp (profinitePowerHom g) = profinitePowerHom (f g) :=
    (existsUnique_profinitePowerHom (f g)).unique
      (fun n => by
        change f (profinitePowerHom g (Multiplicative.ofAdd (n : ProfiniteInteger))) = _
        rw [profinitePowerHom_int, map_zpow]) (profinitePowerHom_int (f g))
  exact DFunLike.congr_fun h (Multiplicative.ofAdd a)

/-- An element commutes with each of its profinite powers. -/
theorem commute_profinitePowerHom (g : G) (a : ProfiniteInteger) :
    Commute g (profinitePowerHom g (Multiplicative.ofAdd a)) := by
  have h := (Commute.all (Multiplicative.ofAdd (1 : ProfiniteInteger))
    (Multiplicative.ofAdd a)).map (profinitePowerHom g)
  rw [profinitePowerHom_one] at h
  exact h

end ProCGroups.Completion
