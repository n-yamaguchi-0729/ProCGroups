/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.PadicAbelianization
public import Nyll.ProCGroups.Abelian.MaximalAbelianProP
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# The canonical p-adic module on actual abelian pro-p groups

Scalar multiplication is the already constructed continuous p-adic power, not a module
structure postulated from a rank formula. Continuous group coordinates are automatically
linear by density of integer exponents.
-/

@[expose] public section

noncomputable section

universe u

namespace ProCGroups.Abelian

open ProCGroups.Completion ProCGroups.ProC

variable (p : ℕ) [Fact p.Prime]
  {G : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  (hG : HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) G)

/-- P-adic powers preserve multiplication in an abelian group. -/
theorem padicPowerHom_mul_base (g h : G) (a : ℤ_[p]) :
    padicPowerHom p hG (g * h) (Multiplicative.ofAdd a) =
      padicPowerHom p hG g (Multiplicative.ofAdd a) *
        padicPowerHom p hG h (Multiplicative.ofAdd a) := by
  have heq : (fun z : ℤ_[p] => padicPowerHom p hG (g * h) (Multiplicative.ofAdd z)) =
      fun z => padicPowerHom p hG g (Multiplicative.ofAdd z) *
        padicPowerHom p hG h (Multiplicative.ofAdd z) := by
    apply (PadicInt.denseRange_intCast (p := p)).equalizer
      ((padicPowerHom p hG _).continuous.comp continuous_ofAdd)
      (((padicPowerHom p hG g).continuous.comp continuous_ofAdd).mul
        ((padicPowerHom p hG h).continuous.comp continuous_ofAdd))
    funext m
    change padicPowerHom p hG (g * h) (Multiplicative.ofAdd (m : ℤ_[p])) =
      padicPowerHom p hG g (Multiplicative.ofAdd (m : ℤ_[p])) *
        padicPowerHom p hG h (Multiplicative.ofAdd (m : ℤ_[p]))
    rw [padicPowerHom_int, padicPowerHom_int, padicPowerHom_int, mul_zpow]
  exact congrFun heq a

/-- The identity has trivial p-adic powers. -/
theorem padicPowerHom_one_base (a : ℤ_[p]) :
    padicPowerHom p hG (1 : G) (Multiplicative.ofAdd a) = 1 := by
  have heq : (fun z : ℤ_[p] => padicPowerHom p hG (1 : G) (Multiplicative.ofAdd z)) =
      fun _ => (1 : G) := by
    apply (PadicInt.denseRange_intCast (p := p)).equalizer
      ((padicPowerHom p hG _).continuous.comp continuous_ofAdd) continuous_const
    funext m
    change padicPowerHom p hG (1 : G) (Multiplicative.ofAdd (m : ℤ_[p])) = 1
    rw [padicPowerHom_int, one_zpow]
  exact congrFun heq a

/-- The canonical p-adic scalar action is continuous powering on the original group. -/
@[reducible] def abelianProPModule : Module ℤ_[p] (Additive G) where
  smul a g := Additive.ofMul (padicPowerHom p hG g.toMul (Multiplicative.ofAdd a))
  one_smul g := padicPowerHom_one p hG g.toMul
  mul_smul a b g := by
    change padicPowerHom p hG g.toMul (Multiplicative.ofAdd (a * b)) =
      padicPowerHom p hG (padicPowerHom p hG g.toMul (Multiplicative.ofAdd b))
        (Multiplicative.ofAdd a)
    rw [padicPowerHom_mul, mul_comm a b]
  smul_zero a := padicPowerHom_one_base p hG a
  smul_add a g h := padicPowerHom_mul_base p hG g.toMul h.toMul a
  add_smul a b g := (padicPowerHom p hG g.toMul).map_mul
    (Multiplicative.ofAdd a) (Multiplicative.ofAdd b)
  zero_smul g := (padicPowerHom p hG g.toMul).map_one

/-- Every continuous coordinate homomorphism respects the canonical p-adic scalars. -/
theorem continuous_coordinate_padic_smul
    {I : Type u} (e : G →ₜ* (I → ULift.{u} (Multiplicative ℤ_[p])))
    (a : ℤ_[p]) (g : Additive G) (i : I) :
    let : Module ℤ_[p] (Additive G) := abelianProPModule p hG
    (e ((a • g).toMul) i).down.toAdd = a * (e g.toMul i).down.toAdd := by
  intro moduleG
  have heq : (fun z : ℤ_[p] =>
      (e (padicPowerHom p hG g.toMul (Multiplicative.ofAdd z)) i).down.toAdd) =
      fun z => z * (e g.toMul i).down.toAdd := by
    apply (PadicInt.denseRange_intCast (p := p)).equalizer
      ((continuous_toAdd.comp continuous_uliftDown).comp
        (((continuous_apply i).comp e.continuous).comp
          ((padicPowerHom p hG g.toMul).continuous.comp continuous_ofAdd)))
      (continuous_id.mul continuous_const)
    funext m
    change (e (padicPowerHom p hG g.toMul (Multiplicative.ofAdd (m : ℤ_[p]))) i).down.toAdd =
      (m : ℤ_[p]) * (e g.toMul i).down.toAdd
    rw [padicPowerHom_int, map_zpow]
    change m • (e g.toMul i).down.toAdd = (m : ℤ_[p]) * (e g.toMul i).down.toAdd
    rw [zsmul_eq_mul]
  exact congrFun heq a

/-- A continuous p-adic product presentation is a linear equivalence for the actual action. -/
def padicProductLinearEquiv {I : Type u}
    (e : G ≃ₜ* (I → ULift.{u} (Multiplicative ℤ_[p]))) :
    let : Module ℤ_[p] (Additive G) := abelianProPModule p hG
    Additive G ≃ₗ[ℤ_[p]] (I → ℤ_[p]) := by
  intro moduleG
  exact {
    toFun g i := (e g.toMul i).down.toAdd
    invFun a := Additive.ofMul (e.symm (fun i => ULift.up (Multiplicative.ofAdd (a i))))
    left_inv g := by
      change e.symm (fun i => ULift.up (Multiplicative.ofAdd (e g.toMul i).down.toAdd)) = g.toMul
      exact e.symm_apply_apply g.toMul
    right_inv a := by
      funext i
      change (e (e.symm (fun j => ULift.up (Multiplicative.ofAdd (a j)))) i).down.toAdd = a i
      rw [e.apply_symm_apply]
      rfl
    map_add' g h := by
      funext i
      change (e (g.toMul * h.toMul) i).down.toAdd = _
      rw [map_mul]
      rfl
    map_smul' a g := funext (continuous_coordinate_padic_smul p hG
      { e.toMonoidHom with continuous_toFun := e.continuous } a g) }


/-- A continuous homomorphism of actual abelian pro-p groups is p-adically linear. -/
def continuousHom_padicLinearMap
    {H : Type u} [CommGroup H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace H] [T2Space H] [TotallyDisconnectedSpace H]
    (hH : HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) H) (f : G →ₜ* H) :
    let : Module ℤ_[p] (Additive G) := abelianProPModule p hG
    let : Module ℤ_[p] (Additive H) := abelianProPModule p hH
    Additive G →ₗ[ℤ_[p]] Additive H := by
  intro moduleG moduleH
  exact
    { toFun g := Additive.ofMul (f g.toMul)
      map_add' g h := f.map_mul g.toMul h.toMul
      map_smul' a g := map_padicPowerHom p hG hH f g.toMul a }

end ProCGroups.Abelian

namespace ProCGroups.Abelian.AbelianProPQuotient

variable (p : ℕ) [Fact p.Prime]
  (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

/-- The actual maximal abelian pro-p quotient carries its canonical p-adic module. -/
instance padicModule : Module ℤ_[p] (Additive (AbelianProPQuotient p G)) :=
  abelianProPModule p (hasOpenNormalBasisInClass p G)


/-- The actual maximal-quotient map, with its canonical p-adic linear structure. -/
def mapLinear
    {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace H] [T2Space H] [TotallyDisconnectedSpace H] (f : G →ₜ* H) :
    Additive (AbelianProPQuotient p G) →ₗ[ℤ_[p]] Additive (AbelianProPQuotient p H) :=
  continuousHom_padicLinearMap p (hasOpenNormalBasisInClass p G)
    (hasOpenNormalBasisInClass p H) (map p f)

/-- Surjective group maps induce surjections of the original p-adic abelian quotients. -/
theorem mapLinear_surjective
    {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace H] [T2Space H] [TotallyDisconnectedSpace H] (f : G →ₜ* H)
    (hf : Function.Surjective f) : Function.Surjective (mapLinear p G f) := by
  intro a
  obtain ⟨h, hh⟩ := surjective_mk p H a.toMul
  obtain ⟨g, hg⟩ := hf h
  refine ⟨Additive.ofMul (mk p G g), ?_⟩
  change map p f (mk p G g) = a.toMul
  rw [map_apply_mk, hg, hh]

end ProCGroups.Abelian.AbelianProPQuotient
