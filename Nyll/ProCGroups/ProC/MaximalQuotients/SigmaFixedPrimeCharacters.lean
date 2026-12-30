/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.ProC.MaximalQuotients.ResidualAbelianizationPrimePowers
public import Nyll.ProCGroups.Abelian.TopologicalAbelianization

/-!
# Full Sigma conjugation controls every allowed prime-power character

The existing residual comparison expresses the difference of two abelian classes as an
arbitrary allowed prime-power power. Evaluation by a finite exponent character kills this
difference. Sigma remains the original set throughout; no replacement of the mixed quotient
is made.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.ProC

open ProCGroups.Abelian

universe u v

/-- Trivial conjugation on the full Sigma residual abelianization fixes every
continuous character killed by a power of any one prime belonging to Sigma. -/
theorem character_conj_eq_of_sigmaResidualAbelianization_eq_one
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (sigma : Set ℕ) (N : Subgroup G) [N.Normal] (hN : IsClosed (N : Set G))
    (g : G)
    (hg : residualAbelianizationQuotientConjugation
      (FiniteGroupClass.sigmaGroup_fullFormation sigma) N hN (QuotientGroup.mk' N g) = 1)
    (p : ℕ) (hp : p.Prime) (hpsigma : p ∈ sigma) (s : ℕ)
    {B : Type v} [CommGroup B] [TopologicalSpace B] [IsTopologicalGroup B] [T2Space B]
    (χ : N →ₜ* B) (hpow : ∀ b : B, b ^ (p ^ s) = 1) (x : N) :
    χ (MulAut.conjNormal g x) = χ x := by
  have : CompactSpace N := hN.isClosedEmbedding_subtypeVal.compactSpace
  let R := proCResidualCore (FiniteGroupClass.sigmaGroup sigma) N
  let π : N →ₜ* (N ⧸ R) := ⟨QuotientGroup.mk' R, QuotientGroup.continuous_mk⟩
  have heq :
      TopologicalAbelianization.map π (TopologicalAbelianization.mk N (MulAut.conjNormal g x)) =
        TopologicalAbelianization.map π (TopologicalAbelianization.mk N x) := by
    have h := DFunLike.congr_fun hg
      (TopologicalAbelianization.mk (N ⧸ R) (QuotientGroup.mk' R x))
    change TopologicalAbelianization.congr
        (residualQuotientConjugationContinuousMulEquiv
          (FiniteGroupClass.sigmaGroup_fullFormation sigma) N hN g)
        (TopologicalAbelianization.mk (N ⧸ R) (QuotientGroup.mk' R x)) =
      TopologicalAbelianization.mk (N ⧸ R) (QuotientGroup.mk' R x) at h
    rw [TopologicalAbelianization.congr_apply_mk,
      residualQuotientConjugationContinuousMulEquiv_apply_mk] at h
    rw [TopologicalAbelianization.map_apply_mk, TopologicalAbelianization.map_apply_mk]
    change TopologicalAbelianization.mk (N ⧸ R)
        (QuotientGroup.mk' R (MulAut.conjNormal g x)) =
      TopologicalAbelianization.mk (N ⧸ R) (QuotientGroup.mk' R x)
    exact h
  obtain ⟨b, hb⟩ :=
    (residualAbelianization_map_eq_iff_primePower (sigma := sigma) N
      (TopologicalAbelianization.mk N (MulAut.conjNormal g x))
      (TopologicalAbelianization.mk N x)).mp heq p hpsigma hp (s + 1) (Nat.succ_pos s)
  let χab := TopologicalAbelianization.lift χ
  have hpow' : χab b ^ (p ^ (s + 1)) = 1 := by
    rw [pow_succ, pow_mul, hpow, one_pow]
  have h := congrArg χab hb
  rw [map_mul, map_pow, hpow', mul_one] at h
  simpa only [χab, TopologicalAbelianization.lift_apply_mk] using h

end ProCGroups.ProC
