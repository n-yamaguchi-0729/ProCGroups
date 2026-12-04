/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Transvection
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Topology.Instances.Matrix

/-! # Centralizers of open subgroups in the general linear group -/

public section

open Filter
open scoped Topology

namespace Matrix.GeneralLinearGroup

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

private def transvectionUnit {i j : n} (hij : i ≠ j) (c : R) : GL n R :=
  ⟨transvection i j c, transvection i j (-c),
    by rw [transvection_mul_transvection_same _ _ hij, add_neg_cancel, transvection_zero],
    by rw [transvection_mul_transvection_same _ _ hij, neg_add_cancel, transvection_zero]⟩

variable [TopologicalSpace R] [IsTopologicalRing R]

private theorem continuous_transvectionUnit {i j : n} (hij : i ≠ j) :
    Continuous (transvectionUnit (R := R) hij) := by
  have h : Continuous (transvection i j (R := R)) := by
    apply continuous_matrix
    intro a b
    change Continuous (fun c : R => (1 : Matrix n n R) a b + single i j c a b)
    apply continuous_const.add
    change Continuous (fun c : R => if i = a ∧ j = b then c else 0)
    exact continuous_id.if_const _ continuous_const
  exact Units.continuous_iff.mpr ⟨h, h.comp continuous_neg⟩

/-- A matrix centralizing an open subgroup of the general linear group over a
topological domain is scalar, provided zero is a limit point of nonzero scalars. -/
theorem mem_range_scalar_of_centralizes_open
    [IsDomain R] [NeBot (𝓝[≠] (0 : R))]
    (U : OpenSubgroup (GL n R)) {A : GL n R} (hA : ∀ u ∈ U, Commute u A) :
    (A : Matrix n n R) ∈ Set.range (Matrix.scalar n) := by
  apply Matrix.mem_range_scalar_of_commute_single
  intro i j hij
  have hzero : transvectionUnit (R := R) hij 0 = 1 :=
    Units.ext (transvection_zero i j)
  have hmem : (0 : R) ∈ transvectionUnit hij ⁻¹' (U : Set (GL n R)) := by
    change transvectionUnit hij 0 ∈ U
    rw [hzero]
    exact U.one_mem
  have hnear : ∀ᶠ c in 𝓝[≠] (0 : R), transvectionUnit hij c ∈ U :=
    mem_nhdsWithin_of_mem_nhds
      ((U.isOpen.preimage (continuous_transvectionUnit hij)).mem_nhds hmem)
  have hnonzero : ∀ᶠ c in 𝓝[≠] (0 : R), c ≠ 0 := self_mem_nhdsWithin
  obtain ⟨c, hc, hc₀⟩ := (hnear.and hnonzero).exists
  have hcomm := congrArg Units.val (hA _ hc).eq
  change transvection i j c * (A : Matrix n n R) =
    (A : Matrix n n R) * transvection i j c at hcomm
  have hsingle : single i j c * (A : Matrix n n R) =
      (A : Matrix n n R) * single i j c := by
    simp only [transvection, add_mul, mul_add, one_mul, mul_one] at hcomm
    exact add_left_cancel hcomm
  have hscale : c • single i j (1 : R) = single i j c := by
    rw [smul_single, smul_eq_mul, mul_one]
  rw [← hscale, smul_mul_assoc, mul_smul_comm] at hsingle
  exact smul_right_injective (Matrix n n R) hc₀ hsingle


/-- In particular the centralizer of an open subgroup of
\(\operatorname{GL}_n(\mathbf Z_p)\) acts by scalars on the standard module. -/
theorem mem_range_scalar_of_centralizes_open_padic
    (p : ℕ) [Fact p.Prime] (U : OpenSubgroup (GL n ℤ_[p])) {A : GL n ℤ_[p]}
    (hA : ∀ u ∈ U, Commute u A) : (A : Matrix n n ℤ_[p]) ∈ Set.range (Matrix.scalar n) := by
  have hp : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hnorm : ‖(p : ℤ_[p])‖ < 1 := by
    rw [PadicInt.norm_p]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  have hlim : Tendsto (fun m : ℕ => (p : ℤ_[p]) ^ m) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_pow_atTop_nhds_zero_of_norm_lt_one hnorm, ?_⟩
    exact Eventually.of_forall fun m => pow_ne_zero m hp
  let := hlim.neBot
  exact mem_range_scalar_of_centralizes_open U hA

end Matrix.GeneralLinearGroup
