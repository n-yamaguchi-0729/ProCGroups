/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.FullTateConnecting

/-!
# Displacement in division fibres

A finite quotient of the full Tate module by an endomorphism is constant
on fibres of any projection whose index kills that quotient. In a division
fibre over a fixed point the quotient of the Frobenius displacement is the
integral connecting class, with the sign fixed by Fⁿ − 1.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.FullTateModule

variable {M : Type*} [AddCommGroup M] (f : M →+ M)
variable [Finite f.ker] [∀ n : ℕ+, Finite (torsionLevel M n)]
variable (hdiv : ∀ m : ℕ, m ≠ 0 → Function.Surjective (fun x : M => m • x))

local notation "T" => FullTateModule M

include hdiv in
/-- The cardinality of the fixed subgroup kills the full integral
cokernel, so a finite level for the division cover always exists. -/
theorem kernelOrder_nsmul_cokernel (c : T ⧸ (map f).range) :
    (kernelOrder f : ℕ) • c = 0 := by
  obtain ⟨b, rfl⟩ := QuotientAddGroup.mk'_surjective (map f).range c
  rw [← map_nsmul]
  exact (QuotientAddGroup.eq_zero_iff _).mpr (card_ker_nsmul_mem_range f hdiv b)

/-- The quotient map from an actual torsion group to the integral cokernel
of the induced Tate endomorphism. -/
def torsionCokernelMap (m : ℕ+) (hm : ∀ c : T ⧸ (map f).range, (m : ℕ) • c = 0) :
    torsionLevel M m →+ T ⧸ (map f).range :=
  (character_factors_through_projection m (projection_surjective_of_divisible hdiv m)
    (QuotientAddGroup.mk' (map f).range) hm).choose

omit [Finite f.ker] [∀ n : ℕ+, Finite (torsionLevel M n)] in
/-- On projected Tate families this is the original quotient map. -/
theorem torsionCokernelMap_projection (m : ℕ+)
    (hm : ∀ c : T ⧸ (map f).range, (m : ℕ) • c = 0) (x : T) :
    torsionCokernelMap f hdiv m hm (projection M m x) = QuotientAddGroup.mk' (map f).range x :=
  DFunLike.congr_fun
    (character_factors_through_projection m (projection_surjective_of_divisible hdiv m)
      (QuotientAddGroup.mk' (map f).range) hm).choose_spec x

omit [Finite f.ker] [∀ n : ℕ+, Finite (torsionLevel M n)] in
/-- Every sheet label is represented by a torsion point. -/
theorem torsionCokernelMap_surjective (m : ℕ+)
    (hm : ∀ c : T ⧸ (map f).range, (m : ℕ) • c = 0) :
    Function.Surjective (torsionCokernelMap f hdiv m hm) := by
  intro c
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective (map f).range c
  exact ⟨_, torsionCokernelMap_projection f hdiv m hm x⟩

/-- The displacement of every m-division point over z has the same
quotient label. For f = Fⁿ − 1 the displacement is Fⁿ(y) − y. -/
theorem torsionCokernelMap_division (m : ℕ+)
    (hm : ∀ c : T ⧸ (map f).range, (m : ℕ) • c = 0)
    (z : f.ker) (y : M) (hy : (m : ℕ) • y = z.val)
    (w : torsionLevel M m) (hw : w.val = f y) :
    torsionCokernelMap f hdiv m hm w = connectingEquiv f hdiv z := by
  let d := kernelOrder f
  have hdy : ((d * m : ℕ+) : ℕ) • y = 0 := by
    rw [PNat.mul_coe, mul_nsmul', hy]
    exact congrArg Subtype.val (card_nsmul_eq_zero' (x := z))
  obtain ⟨u, hu⟩ := projection_surjective_of_divisible hdiv (d * m) ⟨y, hdy⟩
  have hey : evaluation M (d * m) u = y := congrArg Subtype.val hu
  have hez : evaluation M d u = z.val := by
    rw [← evaluation_compatible u d m, hey, hy]
  have hf : evaluation M d (map f u) = 0 := by
    rw [evaluation_map, hez]
    exact z.property
  obtain ⟨v, hv⟩ := exists_nsmul_eq_of_evaluation_eq_zero d _ hf
  have hwv : w = projection M m v := by
    apply Subtype.ext
    change w.val = evaluation M m v
    rw [hw, ← hey, ← evaluation_map, ← hv, map_nsmul, mul_comm d m, evaluation_compatible]
  rw [hwv, torsionCokernelMap_projection, connectingEquiv_apply f hdiv z d u v hez hv.symm]

end ProCGroups.FullTateModule
