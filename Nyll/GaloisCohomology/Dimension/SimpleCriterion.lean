/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.Dimension.SimpleCoefficients

/-!
# Testing p-dimension on simple modules

Dévissage along invariant submodules of a finite coefficient module
reduces the test in degree n+1 to simple p-primary modules. No extra
finiteness hypothesis is needed in the resulting criterion.
-/

@[expose] public section

noncomputable section
universe u
open CategoryTheory TopRep AddCommGroup

namespace ContinuousCohomology

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

variable [CompactSpace G] {p : ℕ}

/-- Vanishing for simple p-primary modules implies vanishing for finite p-killed modules. -/
theorem eq_zero_of_simple_coefficients (i : ℕ)
    (h : ∀ (A : TopRep.{u} ℤ G) [DiscreteTopology A],
      Continuous (fun t : G × A ↦ A.ρ t.1 t.2) → IsSimpleCoefficient A →
      primaryComponent A p = ⊤ → ∀ x : continuousCohomology i A, x = 0)
    (A : TopRep.{u} ℤ G) [Finite A] [DiscreteTopology A]
    (hA : Continuous (fun t : G × A ↦ A.ρ t.1 t.2)) (he : ∀ a : A, p • a = 0) :
    ∀ x : continuousCohomology i A, x = 0 := by
  classical
  suffices step : ∀ m : ℕ, ∀ (B : TopRep.{u} ℤ G) [Finite B] [DiscreteTopology B],
      Nat.card B = m → Continuous (fun t : G × B ↦ B.ρ t.1 t.2) →
      (∀ b : B, p • b = 0) → ∀ x : continuousCohomology i B, x = 0 by
    exact step _ A rfl hA he
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro B _ _ hcard hB heB
    rcases subsingleton_or_nontrivial B with hb | hb
    · exact cohomology_eq_zero_of_continuousModuleComplex_isZero G B i
        (continuousModuleHomology_isZero_of_subsingleton G B i)
    by_cases hs : IsSimpleCoefficient B
    · exact h B hB hs (primaryComponent_eq_top_of_annihilator heB)
    let : Module ℤ B := B.hV2
    obtain ⟨W, hbW, htW, hW⟩ := exists_proper_invariant_submodule B hs
    obtain ⟨hsmall, hsmall'⟩ := card_submodule_and_quotient_lt W hbW htW
    let I := invariantSubmoduleTopRep ℤ G B W hW
    let : Module ℤ I := I.hV2
    let j : I ⟶ B := invariantSubmoduleInclusion ℤ G B W hW
    have : Finite I := inferInstanceAs (Finite W)
    have : DiscreteTopology I := invariantSubmoduleTopRep_discrete ℤ G B W hW
    have hI := invariantSubmoduleTopRep_action_continuous ℤ G B W hW hB
    have hi := ih _ (hsmall.trans_eq hcard) I rfl hI (fun a ↦ Subtype.ext (heB a.val))
    let V := LinearMap.range j.hom.toContinuousLinearMap.toLinearMap
    have hV := coefficientMapRange_invariant ℤ G I B j
    have heV : V = W := W.range_subtype
    let Q := invariantCoefficientQuotient ℤ G B V hV
    have : Finite (B ⧸ V) := Finite.of_surjective V.mkQ V.mkQ_surjective
    have : Finite Q := inferInstanceAs (Finite (B ⧸ V))
    have : DiscreteTopology Q := invariantCoefficientQuotient_discrete ℤ G B V hV
    have hQ := invariantCoefficientQuotient_action_continuous ℤ G B V hV hB
    have heQ (q : Q) : p • q = 0 := by
      obtain ⟨a, rfl⟩ := invariantCoefficientQuotientProjection_surjective ℤ G B V hV q
      let π := invariantCoefficientQuotientProjection ℤ G B V hV
      exact (map_nsmul π.hom p a).symm.trans ((congrArg π (heB a)).trans (map_zero π.hom))
    have hcardQ : Nat.card Q = Nat.card (B ⧸ W) := by
      change Nat.card (B ⧸ V) = _
      rw [heV]
    have hq := ih _ (hsmall'.trans_eq hcard) Q hcardQ hQ heQ
    let S := coefficientRangeShortComplex ℤ G I B j
    have hS := coefficientRangeContinuousModule_shortExact G I B j Subtype.val_injective hI hB
    exact fun x ↦ eq_zero_of_projection S hS i hi x (hq _)

/-- Ribes–Zalesskii, Proposition 7.1.4 (a)–(c), with the test in a single degree. -/
theorem pDimension_le_iff_simple (hp : p.Prime) (n : ℕ) :
    pDimension G p ≤ n ↔ ∀ (A : TopRep.{u} ℤ G) [DiscreteTopology A],
      Continuous (fun t : G × A ↦ A.ρ t.1 t.2) → IsSimpleCoefficient A →
      primaryComponent A p = ⊤ → ∀ x : continuousCohomology (n + 1) A, x = 0 := by
  constructor
  · intro h A _ hA _ ht
    exact (pDimension_le_iff_primary hp _).mp h (n + 1)
      (Nat.cast_lt.mpr n.lt_succ_self) A hA ht
  · exact fun h ↦ (pDimension_le_iff_finite hp n).mpr (eq_zero_of_simple_coefficients _ h)

end ContinuousCohomology
