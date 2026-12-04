/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.RootsOfUnity.Basic
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Algebra.Group.Subgroup
public import Mathlib.GroupTheory.Index
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# Uniform finite-character bounds for fixed-prime transfer

A character killed by d and valued in n-th roots is valued in gcd(d,n)-th roots. Together
with transfer, this bounds the cohomology upstairs by the cohomology downstairs times an
n-independent torsion bound. Exponential coefficient growth then detects a strict increase
in rank even when the coefficient prime divides the covering degree.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.Abelian

/-- Characters killed by d and valued in n-th roots embed in the characters valued in
actual gcd(d,n)-th roots. This retains the original character values. -/
theorem natCard_rootsCharacter_powerKernel_le
    {G K : Type*} [Group G] [TopologicalSpace G] [CommMonoid K]
    [TopologicalSpace Kˣ] [DiscreteTopology Kˣ]
    (n d : ℕ) [Finite (G →ₜ* rootsOfUnity (d.gcd n) K)] :
    Nat.card (powMonoidHom d :
      (G →ₜ* rootsOfUnity n K) →* (G →ₜ* rootsOfUnity n K)).ker ≤
        Nat.card (G →ₜ* rootsOfUnity (d.gcd n) K) := by
  let P := (powMonoidHom d :
    (G →ₜ* rootsOfUnity n K) →* (G →ₜ* rootsOfUnity n K)).ker
  have hvalues (χ : P) (g : G) : (χ.val g : Kˣ) ^ d.gcd n = 1 := by
    apply pow_gcd_eq_one.mpr
    refine ⟨?_, (χ.val g).property⟩
    have hp : χ.val ^ d = 1 := χ.property
    have h := DFunLike.congr_fun hp g
    change (χ.val ^ d) g = 1 at h
    rw [ContinuousMonoidHom.pow_apply] at h
    exact congrArg Subtype.val h
  let e : P → (G →ₜ* rootsOfUnity (d.gcd n) K) := fun χ =>
    { toMonoidHom :=
        { toFun := fun g => ⟨(χ.val g : Kˣ), hvalues χ g⟩
          map_one' := Subtype.ext
            (congrArg (fun z : rootsOfUnity n K => (z : Kˣ)) χ.val.map_one)
          map_mul' := fun g h => Subtype.ext
            (congrArg (fun z : rootsOfUnity n K => (z : Kˣ)) (χ.val.map_mul g h)) }
      continuous_toFun :=
        Continuous.subtype_mk (continuous_subtype_val.comp χ.val.continuous) (hvalues χ) }
  apply Nat.card_le_card_of_injective e
  intro χ ψ h
  apply Subtype.ext
  apply ContinuousMonoidHom.ext
  intro g
  apply Subtype.ext
  exact congrArg (fun f : G →ₜ* rootsOfUnity (d.gcd n) K => (f g : Kˣ)) h

/-- A transfer relation bounds a finite group's size by the source size and the actual
power-kernel size. No coprimality of the power and coefficient order is needed. -/
theorem natCard_le_of_power_range_le
    {A B : Type*} [Group A] [CommGroup B] [Finite A] [Finite B]
    (f : A →* B) (d c : ℕ)
    (htransfer : ∀ y : B, ∃ x : A, f x = y ^ d)
    (hker : Nat.card (powMonoidHom d : B →* B).ker ≤ c) :
    Nat.card B ≤ c * Nat.card A := by
  let m : B →* B := powMonoidHom d
  have hsub : m.range ≤ f.range := by
    rintro y ⟨z, rfl⟩
    exact htransfer z
  have hrange : Nat.card m.range ≤ Nat.card A := by
    calc
      Nat.card m.range ≤ Nat.card f.range :=
        Nat.card_le_card_of_injective (Subgroup.inclusion hsub)
          (Subgroup.inclusion_injective hsub)
      _ ≤ Nat.card A :=
        Nat.card_le_card_of_surjective f.rangeRestrict f.rangeRestrict_surjective
  calc
    Nat.card B = Nat.card m.ker * Nat.card m.range :=
      (Subgroup.card_ker_mul_card_range m).symm
    _ ≤ c * Nat.card A := Nat.mul_le_mul hker hrange

/-- A uniform finite factor cannot conceal a larger exponent at all prime-power levels.
This is the numerical step which removes the coprime-index restriction from transfer. -/
theorem exponent_le_of_uniform_power_bound
    (p a b c : ℕ) (hp : 1 < p)
    (hbound : ∀ n : ℕ, p ^ (n * b) ≤ c * p ^ (n * a)) : b ≤ a := by
  by_contra hba
  have hab : a + 1 ≤ b := by omega
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt c hp
  have hpos : 0 < p ^ (n * a) := pow_pos (by omega) _
  have hlt : c * p ^ (n * a) < p ^ (n * (a + 1)) := by
    rw [Nat.mul_add, Nat.mul_one, pow_add]
    exact (Nat.mul_lt_mul_of_pos_right hn hpos).trans_eq (mul_comm _ _)
  have hle : p ^ (n * (a + 1)) ≤ p ^ (n * b) :=
    pow_le_pow_right' (by omega : 1 ≤ p) (Nat.mul_le_mul_left n hab)
  exact (not_lt_of_ge (hbound n)) (hlt.trans_le hle)

end ProCGroups.Abelian
