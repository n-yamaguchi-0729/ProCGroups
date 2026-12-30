/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.Dimension.Extension.AcyclicKernel
public import Nyll.GaloisCohomology.Dimension.FiniteCriterion

/-!
# Subadditivity of cohomological dimension in extensions

Shift until the coefficients are acyclic on the kernel. Vanishing then
reduces to the quotient group acting on the fixed vectors of the shifted
coefficients. Only modules annihilated by p are needed for the bound.
-/

@[expose] public section

noncomputable section
universe u
open CategoryTheory TopRep AddCommGroup

namespace ContinuousCohomology

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

variable (K : Subgroup G) (hK : IsClosed (K : Set G))
  (A : TopRep.{u} ℤ G) [DiscreteTopology A]
  (hA : Continuous (fun t : G × A ↦ A.ρ t.1 t.2))
variable {p : ℕ}

omit [T2Space G] [TotallyDisconnectedSpace G] in
/-- The dimension shift preserves a bound on the exponent. -/
theorem coinducedQuotient_nsmul_eq_zero (he : ∀ a : A, p • a = 0)
    (q : coinducedQuotient ℤ G A) : p • q = 0 := by
  have : DiscreteTopology A.coind₁ := coinduced_discreteTopology G A
  rw [← natCast_zsmul, ← int_smul_eq_zsmul (coinducedQuotient ℤ G A).hV2]
  apply coinducedQuotient_smul_eq_zero
  intro a
  exact (int_smul_eq_zsmul A.hV2 p a).trans ((natCast_zsmul a p).trans (he a))

variable [K.Normal]

include hK hA in
/-- A bound for the restriction of a single module suffices for vanishing above
the sum of that bound and the dimension of the quotient. -/
theorem vanishing_of_kernel_bound (hp : p.Prime) (he : ∀ a : A, p • a = 0)
    (n m : ℕ) (hm : pDimension (G ⧸ K) p ≤ m)
    (hn : ∀ i : ℕ, ∀ x : continuousCohomology (n + i + 1) (res K.subtype A), x = 0) :
    ∀ x : continuousCohomology (n + m + 1) A, x = 0 := by
  induction n generalizing A with
  | zero =>
    rw [Nat.zero_add]
    have h (i : ℕ) : ∀ x : continuousCohomology (i + 1) (res K.subtype A), x = 0 := by
      have hi := hn i
      rw [Nat.zero_add] at hi
      exact hi
    apply (vanishing_iff_of_acyclic_kernel K hK A hA h m).mpr
    exact (pDimension_le_iff_succ hp m).mp hm (quotientInvariants A K)
      (quotientInvariants_action_continuous K hA) (fun a ↦ Subtype.ext (he a.val))
  | succ n ih =>
    rw [Nat.succ_add]
    have : DiscreteTopology A.coind₁ := coinduced_discreteTopology G A
    apply (coinducedQuotient_vanishing_iff A hA (n + m)).mpr
    apply ih (coinducedQuotient ℤ G A) (coinducedQuotient_action_continuous ℤ G A hA)
      (coinducedQuotient_nsmul_eq_zero A he)
    intro i
    apply (res_coinducedQuotient_vanishing_iff K hK A hA (n + i)).mp
    have hi := hn i
    rw [Nat.succ_add] at hi
    exact hi

include hK

/-- Ribes–Zalesskii, Proposition 7.4.2(a). A closed normal subgroup and
the corresponding quotient bound the p-dimension of the ambient group. -/
theorem pDimension_le_add_quotient (hp : p.Prime) :
    pDimension G p ≤ pDimension K p + pDimension (G ⧸ K) p := by
  by_cases hk : pDimension K p = ⊤
  · rw [hk, top_add]
    exact le_top
  by_cases hq : pDimension (G ⧸ K) p = ⊤
  · rw [hq, add_top]
    exact le_top
  have : CompactSpace K := hK.isClosedEmbedding_subtypeVal.compactSpace
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hk
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hq
  rw [← hn, ← hm, ← Nat.cast_add]
  apply (pDimension_le_iff_succ hp (n + m)).mpr
  intro B _ hB he
  have : DiscreteTopology (res K.subtype B) := inferInstanceAs (DiscreteTopology B)
  apply vanishing_of_kernel_bound K hK B hB hp he n m hm.ge
  intro i
  have hi : pDimension K p < ↑(n + i + 1) :=
    hn.symm.trans_lt (Nat.cast_lt.mpr (Nat.lt_succ_of_le (Nat.le_add_right _ _)))
  exact vanishesOnExponent_of_pDimension_lt hp hi (res K.subtype B)
    (hB.comp (continuous_subtypeVal.prodMap continuous_id)) he

/-- The full dimension of a profinite extension is subadditive. -/
theorem dimension_le_add_quotient : dimension G ≤ dimension K + dimension (G ⧸ K) := by
  refine iSup_le fun q : Nat.Primes ↦ (pDimension_le_add_quotient K hK q.property).trans ?_
  exact add_le_add (le_iSup (fun s : Nat.Primes ↦ pDimension K s.val) q)
    (le_iSup (fun s : Nat.Primes ↦ pDimension (G ⧸ K) s.val) q)

end ContinuousCohomology
