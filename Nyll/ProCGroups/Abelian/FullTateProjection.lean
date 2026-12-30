/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.FullTateModule
public import Mathlib.Algebra.Category.Grp.Injective
public import Mathlib.Data.Rat.Cast.CharZero

/-!
# Projections from the full Tate module

Divisibility gives a coherent division of any torsion point by extending
its integral multiples to the rational numbers. In the inverse direction,
a compact subset of the full Tate module is detected by its projections.
-/

@[expose] public section

namespace ProCGroups.FullTateModule

variable {M : Type*} [AddCommGroup M]

/-- Every actual torsion point of a divisible group extends to a compatible
family indexed by all positive integers. -/
theorem projection_surjective_of_divisible
    (hdiv : ∀ (m : ℕ), m ≠ 0 → Function.Surjective (fun x : M => m • x)) (n : ℕ+) :
    Function.Surjective (projection M n) := by
  let : IsDivisibleBy M ℕ :=
    (isDivisibleBy_iff_smul_surjective M ℕ).mpr fun {m} => hdiv m
  intro x
  let i := (Int.castRingHom ℚ).toAddMonoidHom
  let g := (LinearMap.toSpanSingleton ℤ M x.val).toAddMonoidHom
  obtain ⟨f, hf⟩ := (Module.Baer.of_isDivisibleBy M).extension_property_addMonoidHom i
    (show Function.Injective i from Int.cast_injective) g
  have h₁ : f 1 = x.val := by
    have h := DFunLike.congr_fun hf 1
    change f ((1 : ℤ) : ℚ) = (1 : ℤ) • x.val at h
    rwa [Int.cast_one, one_smul] at h
  let a (m : ℕ+) := f (((n : ℕ) : ℚ) / (m : ℕ))
  have ha (m : ℕ+) : (m : ℕ) • a m = 0 := by
    have hm : ((m : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr m.ne_zero
    unfold a
    rw [← map_nsmul, nsmul_eq_mul, mul_comm, div_mul_cancel₀ _ hm]
    have hn : ((n : ℕ) : ℚ) = (n : ℕ) • (1 : ℚ) := by rw [nsmul_eq_mul, mul_one]
    rw [hn, map_nsmul, h₁]
    exact x.property
  refine ⟨⟨fun m => ⟨a m, ha m⟩, ?_⟩, ?_⟩
  · intro m k
    apply Subtype.ext
    change (k : ℕ) • a (m * k) = a m
    have hk : ((k : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr k.ne_zero
    unfold a
    rw [← map_nsmul, nsmul_eq_mul, PNat.mul_coe, Nat.cast_mul, ← mul_div_assoc,
      mul_comm ((k : ℕ) : ℚ), mul_div_mul_right _ _ hk]
  · apply Subtype.ext
    change a n = x.val
    unfold a
    rw [div_self (Nat.cast_ne_zero.mpr n.ne_zero), h₁]

attribute [local instance] torsionLevelTopology

/-- A point is in a compact subset if each of its individual torsion
coordinates is attained on that subset. -/
theorem mem_of_projection_mem_compact {S : Set (FullTateModule M)} (hS : IsCompact S)
    (x : FullTateModule M)
    (hx : ∀ n : ℕ+, ∃ y ∈ S, projection M n y = projection M n x) :
    x ∈ S := by
  let T (n : ℕ+) := S ∩ {y | projection M n y = projection M n x}
  have hclosed (n : ℕ+) : IsClosed {y | projection M n y = projection M n x} := by
    let : DiscreteTopology (torsionLevel M n) := ⟨rfl⟩
    exact isClosed_eq (continuous_projection M n) continuous_const
  have hle (m n : ℕ+) : T (m * n) ⊆ T m := by
    intro y hy
    refine ⟨hy.1, ?_⟩
    have h : torsionTransition M m n (projection M (m * n) y) =
        torsionTransition M m n (projection M (m * n) x) :=
      congrArg (torsionTransition M m n) hy.2
    exact (y.property m n).symm.trans (h.trans (x.property m n))
  have hdir : Directed (· ⊇ ·) T := by
    intro n m
    exact ⟨n * m, hle n m, by rw [mul_comm]; exact hle m n⟩
  have hne (n : ℕ+) : (T n).Nonempty := by
    obtain ⟨y, hy, he⟩ := hx n
    exact ⟨y, hy, he⟩
  obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    T hdir hne (fun n => hS.inter_right (hclosed n)) (fun n => hS.isClosed.inter (hclosed n))
  have hall (n : ℕ+) : y ∈ T n := Set.mem_iInter.mp hy n
  have he : y = x := by
    apply ext
    intro n
    exact congrArg Subtype.val (show projection M n y = projection M n x from (hall n).2)
  exact he ▸ (hall 1).1

end ProCGroups.FullTateModule
