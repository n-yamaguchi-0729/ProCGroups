/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/
module

public import Nyll.ProCGroups.Completion.PadicPowers

/-! # Intrinsic p-adic powers on original peripheral parameters -/

@[expose] public section

noncomputable section

open ProCGroups ProCGroups.ProC

namespace ProCGroups.Completion

/-- Multiplication of a continuous p-adic parameter is the intrinsic p-adic
power of its value. Thus the common peripheral scalar is independent of its
chosen roots coordinate. -/
theorem continuousHom_padicScalar_eq_padicPower
    (p : ℕ) [Fact p.Prime]
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (hG : HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) G)
    (f : Multiplicative ℤ_[p] →ₜ* G) (a s : ℤ_[p]) :
    f (Multiplicative.ofAdd (s * a)) =
      padicPowerHom p hG (f (Multiplicative.ofAdd a)) (Multiplicative.ofAdd s) := by
  let y := f (Multiplicative.ofAdd a)
  have h : (fun z : ℤ_[p] => f (Multiplicative.ofAdd (z * a))) =
      (fun z : ℤ_[p] => padicPowerHom p hG y (Multiplicative.ofAdd z)) := by
    apply (PadicInt.denseRange_intCast (p := p)).equalizer
      (f.continuous.comp (continuous_ofAdd.comp (continuous_id.mul continuous_const)))
      ((padicPowerHom p hG y).continuous.comp continuous_ofAdd)
    funext m
    change f (Multiplicative.ofAdd ((m : ℤ_[p]) * a)) =
      padicPowerHom p hG y (Multiplicative.ofAdd (m : ℤ_[p]))
    rw [padicPowerHom_int]
    have hm : Multiplicative.ofAdd ((m : ℤ_[p]) * a) = (Multiplicative.ofAdd a) ^ m := by
      apply Multiplicative.toAdd.injective
      rw [toAdd_zpow, zsmul_eq_mul]
      rfl
    rw [hm, map_zpow]
  exact congrFun h s

/-- A continuous roots parameter that is injective and has full inertia
range gives an isomorphism with that original subgroup. -/
def peripheralParameterEquiv
    {R G : Type*} [Group R] [TopologicalSpace R] [CompactSpace R]
    [Group G] [TopologicalSpace G] [T2Space G]
    (b : R →ₜ* G) (I : Subgroup G) (hr : b.toMonoidHom.range = I)
    (hb : Function.Injective b) :
    { e : R ≃ₜ* I // ∀ t, (e t : G) = b t } := by
  let f : R →* I := (MulEquiv.subgroupCongr hr).toMonoidHom.comp b.toMonoidHom.rangeRestrict
  have hf (t : R) : (f t : G) = b t := rfl
  have hcont : Continuous f := b.continuous.subtype_mk (fun t => (f t).property)
  have hinj : Function.Injective f := fun _ _ h =>
    hb ((hf _).symm.trans ((congrArg Subtype.val h).trans (hf _)))
  have hsurj : Function.Surjective f := by
    intro y
    have hy : (y : G) ∈ b.toMonoidHom.range := hr.ge y.property
    obtain ⟨t, ht⟩ := hy
    exact ⟨t, Subtype.ext ((hf t).trans ht)⟩
  exact ⟨ContinuousMulEquiv.ofBijectiveCompactToT2 f hcont ⟨hinj, hsurj⟩, hf⟩

end ProCGroups.Completion
