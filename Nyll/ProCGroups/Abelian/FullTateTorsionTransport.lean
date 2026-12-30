/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.FullTateProjection
public import Nyll.ProCGroups.Abelian.FullTateModuleMap
public import Nyll.ProCGroups.Abelian.FullTateCharacters

/-!
# Recovering divisible torsion groups from their full Tate modules

The value of a family u at level m represents the fraction u/m modulo
the integral Tate module. Changing the denominator does not affect the
point obtained by transporting the numerator along an additive map.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.FullTateModule

variable {M N : Type*} [AddCommGroup M] [AddCommGroup N]

/-- A relation between two fractions is already an integral congruence
at the product of the denominators. -/
theorem evaluation_eq_of_evaluation_eq (E : FullTateModule M →+ FullTateModule N)
    (m n : ℕ+) (x y : FullTateModule M) (h : evaluation M m x = evaluation M n y) :
    evaluation N m (E x) = evaluation N n (E y) := by
  let z := (n : ℕ) • x - (m : ℕ) • y
  have hz : evaluation M (m * n) z = 0 := by
    unfold z
    rw [map_sub, map_nsmul, map_nsmul, evaluation_compatible, mul_comm m n,
      evaluation_compatible, h, sub_self]
  obtain ⟨u, hu⟩ := exists_nsmul_eq_of_evaluation_eq_zero (m * n) z hz
  have he : evaluation N (m * n) (E z) = 0 := by
    rw [← hu, map_nsmul, map_nsmul]
    exact evaluation_annihilated (E u) (m * n)
  unfold z at he
  rw [map_sub, map_nsmul, map_nsmul, map_sub, map_nsmul, map_nsmul,
    evaluation_compatible, mul_comm m n, evaluation_compatible] at he
  exact sub_eq_zero.mp he

variable (htor : ∀ z : M, ∃ m : ℕ+, (m : ℕ) • z = 0)
variable (hdiv : ∀ m : ℕ, m ≠ 0 → Function.Surjective (fun x : M => m • x))

include htor hdiv in
/-- Every point is represented by a fraction of a Tate family. -/
theorem exists_evaluation_eq_of_torsion (z : M) :
    ∃ (m : ℕ+) (u : FullTateModule M), evaluation M m u = z := by
  obtain ⟨m, hm⟩ := htor z
  obtain ⟨u, hu⟩ := projection_surjective_of_divisible hdiv m ⟨z, hm⟩
  exact ⟨m, u, congrArg Subtype.val hu⟩

include htor hdiv in
/-- An additive map on the full Tate modules induces a unique additive map
on the original divisible torsion groups. -/
theorem existsUnique_torsionMap (E : FullTateModule M →+ FullTateModule N) :
    ∃! f : M →+ N, ∀ (m : ℕ+) (u : FullTateModule M),
      f (evaluation M m u) = evaluation N m (E u) := by
  choose m u hu using exists_evaluation_eq_of_torsion htor hdiv
  let f (z : M) := evaluation N (m z) (E (u z))
  have hf (n : ℕ+) (v : FullTateModule M) : f (evaluation M n v) = evaluation N n (E v) :=
    evaluation_eq_of_evaluation_eq E _ _ _ _ (hu _)
  have hzero : f 0 = 0 := by
    have h := hf 1 0
    rwa [map_zero, map_zero, map_zero] at h
  have hadd (a b : M) : f (a + b) = f a + f b := by
    obtain ⟨i, x, rfl⟩ := exists_evaluation_eq_of_torsion htor hdiv a
    obtain ⟨j, y, rfl⟩ := exists_evaluation_eq_of_torsion htor hdiv b
    have h : evaluation M (i * j) ((j : ℕ) • x + (i : ℕ) • y) =
        evaluation M i x + evaluation M j y := by
      rw [map_add, map_nsmul, map_nsmul, evaluation_compatible, mul_comm i j,
        evaluation_compatible]
    rw [← h, hf, hf, hf, map_add, map_nsmul, map_nsmul, map_add, map_nsmul, map_nsmul,
      evaluation_compatible, mul_comm i j, evaluation_compatible]
  refine ⟨{ toFun := f, map_zero' := hzero, map_add' := hadd }, hf, ?_⟩
  intro g hg
  apply AddMonoidHom.ext
  intro z
  obtain ⟨n, v, rfl⟩ := exists_evaluation_eq_of_torsion htor hdiv z
  exact (hg n v).trans (hf n v).symm

/-- Transport of points by an additive map on the Tate modules. -/
def torsionMap (E : FullTateModule M →+ FullTateModule N) : M →+ N :=
  (existsUnique_torsionMap htor hdiv E).choose

/-- Every torsion coordinate is carried by the same homomorphism. -/
theorem torsionMap_evaluation (E : FullTateModule M →+ FullTateModule N)
    (m : ℕ+) (u : FullTateModule M) :
    torsionMap htor hdiv E (evaluation M m u) = evaluation N m (E u) :=
  (existsUnique_torsionMap htor hdiv E).choose_spec.1 m u

/-- The induced map recovers the original map on full Tate modules. -/
theorem map_torsionMap (E : FullTateModule M →+ FullTateModule N) :
    map (torsionMap htor hdiv E) = E := by
  apply AddMonoidHom.ext
  intro x
  apply ext
  intro m
  exact torsionMap_evaluation htor hdiv E m x

/-- A Tate comparison commuting with an operator induces the same
equivariance on the original point groups. -/
theorem torsionMap_commutes (E : FullTateModule M →+ FullTateModule N)
    (F : M →+ M) (F' : N →+ N)
    (h : ∀ x, E (map F x) = map F' (E x)) (z : M) :
    torsionMap htor hdiv E (F z) = F' (torsionMap htor hdiv E z) := by
  obtain ⟨m, u, rfl⟩ := exists_evaluation_eq_of_torsion htor hdiv z
  rw [← evaluation_map, torsionMap_evaluation, h, evaluation_map, torsionMap_evaluation]

variable (htor' : ∀ z : N, ∃ m : ℕ+, (m : ℕ) • z = 0)
variable (hdiv' : ∀ m : ℕ, m ≠ 0 → Function.Surjective (fun x : N => m • x))

/-- An isomorphism on full Tate modules recovers an isomorphism on
the divisible torsion point groups, simultaneously at all primes. -/
def torsionEquiv (E : FullTateModule M ≃+ FullTateModule N) : M ≃+ N where
  toFun := torsionMap htor hdiv E.toAddMonoidHom
  invFun := torsionMap htor' hdiv' E.symm.toAddMonoidHom
  left_inv z := by
    obtain ⟨m, u, rfl⟩ := exists_evaluation_eq_of_torsion htor hdiv z
    rw [torsionMap_evaluation, torsionMap_evaluation]
    exact congrArg (evaluation M m) (E.symm_apply_apply u)
  right_inv z := by
    obtain ⟨m, u, rfl⟩ := exists_evaluation_eq_of_torsion htor' hdiv' z
    rw [torsionMap_evaluation, torsionMap_evaluation]
    exact congrArg (evaluation N m) (E.apply_symm_apply u)
  map_add' := (torsionMap htor hdiv E.toAddMonoidHom).map_add

end ProCGroups.FullTateModule
