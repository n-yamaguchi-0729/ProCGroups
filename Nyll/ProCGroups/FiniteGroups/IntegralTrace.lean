/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGroups.RootOfUnityMean
public import Mathlib.LinearAlgebra.Eigenspace.Semisimple
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.Data.Multiset.Fintype
public import Mathlib.FieldTheory.Separable

/-!
# Integral normalized traces of finite-order endomorphisms

The eigenvalues, counted with multiplicity, are roots of unity. Equality
of all of them forces the endomorphism to be scalar by semisimplicity.
-/

@[expose] public section

namespace ProCGroups.FiniteGroups

open Module Polynomial

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {n : ℕ} {f : End ℂ V} {z : ℂ}

private theorem eigenvalue_eq_mean (hn : n ≠ 0) (hf : f ^ n = 1)
    (hs : LinearMap.trace ℂ V f = (finrank ℂ V : ℂ) * z)
    (hz : z ≠ 0) (hi : IsIntegral ℤ z) (μ : ℂ) (hμ : f.HasEigenvalue μ) :
    μ = z := by
  classical
  let s := (LinearMap.charpoly f).roots
  have hp (x : s) : (x : ℂ) ^ n = 1 := by
    obtain ⟨v, hv⟩ := (End.hasEigenvalue_iff_isRoot_charpoly f (x : ℂ)).mpr
      (isRoot_of_mem_roots Multiset.coe_mem) |>.exists_hasEigenvector
    refine smul_left_injective (R := ℂ) hv.2 ((hv.pow_apply n).symm.trans ?_)
    rw [hf, one_apply_eq_self]
    exact (one_smul ℂ v).symm
  have hc : Fintype.card s = finrank ℂ V := by
    rw [Multiset.card_coe, ← (IsAlgClosed.splits _).natDegree_eq_card_roots,
      LinearMap.charpoly_natDegree]
  have he : ∑ x : s, (x : ℂ) = (Fintype.card s : ℂ) * z := by
    rw [← Multiset.sum_eq_sum_coe, hc, ← hs,
      End.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits _)]
  have hm : μ ∈ s := (mem_roots (LinearMap.charpoly_monic f).ne_zero).mpr
    ((End.hasEigenvalue_iff_isRoot_charpoly f μ).mp hμ)
  exact eq_of_isIntegral_mean hn hp he hz hi (s.mkToType μ ⟨0, Multiset.count_pos.mpr hm⟩)

/-- A finite-order complex endomorphism with nonzero integral normalized
trace is a scalar endomorphism. -/
theorem scalar_of_integral_normalized_trace (hn : n ≠ 0) (hf : f ^ n = 1)
    (hs : LinearMap.trace ℂ V f = (finrank ℂ V : ℂ) * z)
    (hz : z ≠ 0) (hi : IsIntegral ℤ z) : f = algebraMap ℂ (End ℂ V) z := by
  have hd : f.IsSemisimple := by
    apply End.isSemisimple_of_squarefree_aeval_eq_zero
      (separable_X_pow_sub_C (1 : ℂ) (Nat.cast_ne_zero.mpr hn) one_ne_zero).squarefree
    rw [map_sub, map_pow, aeval_X, hf, map_one, map_one, sub_self]
  have he : f.eigenspace z = ⊤ := by
    apply top_unique
    rw [← hd.iSup_eigenspace_eq_top]
    refine iSup_le fun μ ↦ ?_
    by_cases hμ : f.HasEigenvalue μ
    · exact le_of_eq (congrArg f.eigenspace (eigenvalue_eq_mean hn hf hs hz hi μ hμ))
    · exact (not_ne_iff.mp (End.hasEigenvalue_iff.not.mp hμ)).le.trans bot_le
  exact LinearMap.ext fun x ↦ End.mem_eigenspace_iff.mp (show x ∈ f.eigenspace z by
    rw [he]
    exact Submodule.mem_top)

end ProCGroups.FiniteGroups
