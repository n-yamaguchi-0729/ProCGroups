/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.FullTateConnecting
public import Mathlib.Algebra.Ring.Basic
public import Mathlib.Algebra.Ring.GeomSum

/-!
# One translation for every Frobenius power

A lift difference d in the full Tate module determines a rational fixed
point t. Its connecting class for the nth power is the norm of d. The
same integral division of d gives a single point for all finite extensions.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.FullTateModule

variable {M : Type*} [AddCommGroup M] (F : AddMonoid.End M)

local notation "T" => FullTateModule M

/-- The displacement of the nth Frobenius power, acting on points. -/
def frobeniusDifference (n : ℕ) : M →+ M := (F ^ n - 1 : AddMonoid.End M)

/-- The sum of the first n powers acting on integral Tate families. -/
def frobeniusNorm (n : ℕ) : T →+ T := map (∑ i ∈ Finset.range n, F ^ i : AddMonoid.End M)

/-- The norm is the translation obtained by iterating an affine action. -/
theorem frobeniusNorm_apply (n : ℕ) (x : T) :
    frobeniusNorm F n x = ∑ i ∈ Finset.range n, map (F ^ i) x := by
  induction n with
  | zero =>
    rw [Finset.range_zero, Finset.sum_empty]
    apply ext
    intro m
    rw [map_zero]
    exact congrArg (fun g : AddMonoid.End M => g (evaluation M m x))
      (show (∑ i ∈ Finset.range 0, F ^ i) = 0 by rw [Finset.range_zero, Finset.sum_empty])
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    apply ext
    intro m
    rw [map_add]
    exact congrArg (fun g : AddMonoid.End M => g (evaluation M m x))
      (Finset.sum_range_succ (fun i => F ^ i) n)

/-- Telescoping on integral families, including the p-primary component. -/
theorem frobeniusNorm_difference (n : ℕ) (x : T) :
    frobeniusNorm F n (map (frobeniusDifference F 1) x) = map (frobeniusDifference F n) x := by
  apply ext
  intro m
  have h : (∑ i ∈ Finset.range n, F ^ i) * (F ^ 1 - 1) = F ^ n - 1 := by
    rw [pow_one, geom_sum_mul]
  exact congrArg (fun g : AddMonoid.End M => g (evaluation M m x)) h

variable [Finite (frobeniusDifference F 1).ker]
variable [∀ n : ℕ+, Finite (torsionLevel M n)]
variable (hdiv : ∀ m : ℕ, m ≠ 0 → Function.Surjective (fun x : M => m • x))

include hdiv in
/-- A single F-fixed point accounts for the translations at all powers.
The statement uses the class in the full integral cokernel for each n. -/
theorem exists_frobenius_translation (d : T) :
    ∃ t : M, F t = t ∧ ∀ (n : ℕ) [Finite (frobeniusDifference F n).ker],
      ∃ h : t ∈ (frobeniusDifference F n).ker,
        connectingEquiv (frobeniusDifference F n) hdiv ⟨t, h⟩ =
          QuotientAddGroup.mk' (map (frobeniusDifference F n)).range
            (∑ i ∈ Finset.range n, map (F ^ i) d) := by
  let m := kernelOrder (frobeniusDifference F 1)
  obtain ⟨u, hu⟩ := card_ker_nsmul_mem_range (frobeniusDifference F 1) hdiv d
  have norm (n : ℕ) : map (frobeniusDifference F n) u = (m : ℕ) • frobeniusNorm F n d := by
    rw [← frobeniusNorm_difference, hu, map_nsmul]
  have ht (n : ℕ) : evaluation M m u ∈ (frobeniusDifference F n).ker := by
    rw [AddMonoidHom.mem_ker, ← evaluation_map, norm, map_nsmul]
    exact evaluation_annihilated _ m
  refine ⟨evaluation M m u, ?_, ?_⟩
  · have h := AddMonoidHom.mem_ker.mp (ht 1)
    unfold frobeniusDifference at h
    rw [pow_one] at h
    exact sub_eq_zero.mp h
  · intro n _
    refine ⟨ht n, ?_⟩
    rw [← frobeniusNorm_apply]
    exact connectingEquiv_apply _ hdiv _ m u _ rfl (norm n)

end ProCGroups.FullTateModule
