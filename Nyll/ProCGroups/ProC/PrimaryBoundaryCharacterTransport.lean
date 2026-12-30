/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Completion.PadicPowers
public import Nyll.ProCGroups.Abelian.PrimaryBoundaryRelations

/-!
# Finite characters of the primary boundary maps

A continuous finite p-power character factors canonically through primary
reduction. A common p-adic scalar on the primary boundary parameters then
becomes its literal finite residue on their original character values.
-/

@[expose] public section

noncomputable section

open ProCGroups ProCGroups.Completion

namespace ProCGroups.ProC

attribute [local instance] proCResidualCore_isClosed

variable (p : ℕ) [Fact p.Prime]

/-- A finite exponent reads the scalar on a continuous p-adic parameter
as its ordinary residue power. -/
theorem continuousHom_padicScalar_eq_pow
    {H : Type*} [Group H] [TopologicalSpace H] [DiscreteTopology H]
    (f : Multiplicative ℤ_[p] →ₜ* H) (n : ℕ)
    (u a : ℤ_[p]) (hkill : f (Multiplicative.ofAdd a) ^ p ^ n = 1) :
    f (Multiplicative.ofAdd (u * a)) =
      f (Multiplicative.ofAdd a) ^ (u.toZModPow n).val := by
  let y := f (Multiplicative.ofAdd a)
  let q := finitePadicPower p y n hkill
  have heq : (fun x : ℤ_[p] => f (Multiplicative.ofAdd (x * a))) =
      (fun x : ℤ_[p] => q (Multiplicative.ofAdd x)) := by
    apply (PadicInt.denseRange_intCast (p := p)).equalizer
      (f.continuous.comp (continuous_ofAdd.comp (continuous_id.mul continuous_const)))
      (q.continuous.comp continuous_ofAdd)
    funext m
    change f (Multiplicative.ofAdd ((m : ℤ_[p]) * a)) =
      q (Multiplicative.ofAdd (m : ℤ_[p]))
    have hmul : Multiplicative.ofAdd ((m : ℤ_[p]) * a) = (Multiplicative.ofAdd a) ^ m := by
      apply Multiplicative.toAdd.injective
      rw [toAdd_zpow, zsmul_eq_mul]
      rfl
    rw [hmul, map_zpow]
    exact (finitePadicPower_int p y n hkill m).symm
  calc
    f (Multiplicative.ofAdd (u * a)) = q (Multiplicative.ofAdd u) := congrFun heq u
    _ = y ^ (u.toZModPow n).val := by
      change finiteCyclicPower p y n hkill (Multiplicative.ofAdd (u.toZModPow n)) = _
      simpa only [Int.cast_natCast, ZMod.natCast_zmod_val, zpow_natCast] using
        finiteCyclicPower_int p y n hkill ((u.toZModPow n).val : ℤ)

section FiniteCharacter

variable {A H : Type*} [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]
    [Group H] [TopologicalSpace H] [DiscreteTopology H] [Finite H]

/-- The original finite character descends to the actual maximal pro-p quotient. -/
def finitePrimaryCharacter (χ : A →ₜ* H) (n : ℕ) (hkill : ∀ x : H, x ^ p ^ n = 1) :
    (A ⧸ proCResidualCore (FiniteGroupClass.pGroup p) A) →ₜ* H := by
  have hH : FiniteGroupClass.pGroup p H :=
    ⟨inferInstance, isPGroup_iff_pow_pow_eq_one.mpr (fun x => ⟨n, hkill x⟩)⟩
  have hbasis : HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) H :=
    HasOpenNormalBasisInClass.of_finite_discrete
      (FiniteGroupClass.pGroup_formation p).quotientClosed hH
  exact QuotientGroup.liftₜ _ χ (primaryResidual_le_proP_kernel p hbasis χ)

/-- Primary reduction retains the literal finite character value. -/
@[simp] theorem finitePrimaryCharacter_mk (χ : A →ₜ* H) (n : ℕ)
    (hkill : ∀ x : H, x ^ p ^ n = 1) (a : A) :
    finitePrimaryCharacter p χ n hkill
      (QuotientGroup.mk' (proCResidualCore (FiniteGroupClass.pGroup p) A) a) = χ a := rfl

end FiniteCharacter

/-- The comparison on the actual primary boundary sends each finite character
value to the power dictated by the common p-adic scalar. -/
theorem primaryBoundary_character_transport_eq_pow
    {R A B H : Type*}
    [CommGroup R] [TopologicalSpace R] [IsTopologicalGroup R]
    [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]
    [CompactSpace A] [T2Space A] [TotallyDisconnectedSpace A]
    [CommGroup B] [TopologicalSpace B] [IsTopologicalGroup B]
    [CompactSpace B] [T2Space B] [TotallyDisconnectedSpace B]
    [Group H] [TopologicalSpace H] [DiscreteTopology H] [Finite H]
    (b : R →ₜ* A) (c : R →ₜ* B)
    (α : (A ⧸ proCResidualCore (FiniteGroupClass.pGroup p) A) ≃*
      (B ⧸ proCResidualCore (FiniteGroupClass.pGroup p) B))
    (e : Multiplicative ℤ_[p] ≃ₜ* (R ⧸ proCResidualCore (FiniteGroupClass.pGroup p) R))
    (u : ℤ_[p])
    (hu : ∀ a : ℤ_[p], α (primaryQuotientMap p b (e (Multiplicative.ofAdd a))) =
      primaryQuotientMap p c (e (Multiplicative.ofAdd (u * a))))
    (χ : B →ₜ* H) (n : ℕ) (hkill : ∀ x : H, x ^ p ^ n = 1) (t : R) :
    finitePrimaryCharacter p χ n hkill
        (α (QuotientGroup.mk' (proCResidualCore (FiniteGroupClass.pGroup p) A) (b t))) =
      χ (c t) ^ (u.toZModPow n).val := by
  let χ₀ := finitePrimaryCharacter p χ n hkill
  let q := QuotientGroup.mk' (proCResidualCore (FiniteGroupClass.pGroup p) R)
  let f := (χ₀.comp (primaryQuotientMap p c)).comp
    (ContinuousMonoidHom.ofClass e)
  obtain ⟨x, hx⟩ := e.surjective (q t)
  let a := x.toAdd
  have ha : e (Multiplicative.ofAdd a) = q t := hx
  have hb : QuotientGroup.mk' (proCResidualCore (FiniteGroupClass.pGroup p) A) (b t) =
      primaryQuotientMap p b (e (Multiplicative.ofAdd a)) := by
    rw [ha, primaryQuotientMap_apply_mk]
  have hc : f (Multiplicative.ofAdd a) = χ (c t) := by
    change χ₀ (primaryQuotientMap p c (e (Multiplicative.ofAdd a))) = _
    rw [ha]
    change χ₀ (primaryQuotientMap p c
      (QuotientGroup.mk' (proCResidualCore (FiniteGroupClass.pGroup p) R) t)) = _
    simpa only [primaryQuotientMap_apply_mk] using finitePrimaryCharacter_mk p χ n hkill (c t)
  calc
    _ = f (Multiplicative.ofAdd (u * a)) := by
      change χ₀ (α (QuotientGroup.mk' _ (b t))) =
        χ₀ (primaryQuotientMap p c (e (Multiplicative.ofAdd (u * a))))
      rw [hb, hu]
    _ = f (Multiplicative.ofAdd a) ^ (u.toZModPow n).val :=
      continuousHom_padicScalar_eq_pow p f n u a (hkill _)
    _ = χ (c t) ^ (u.toZModPow n).val := congrArg (· ^ (u.toZModPow n).val) hc

end ProCGroups.ProC
