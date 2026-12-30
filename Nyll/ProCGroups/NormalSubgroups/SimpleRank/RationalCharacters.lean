/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.NormalSubgroups.SimpleRank.PrimeCharacters
public import Nyll.ProCGroups.Abelian.RationalSeparation
public import Nyll.ProCGroups.FiniteGroups.SimpleQuotients

/-!
# Prime ranks and discrete rational characters

Every nonzero continuous map from a compact group to a discrete abelian
group has a finite abelian image and thus yields a simple quotient of
prime order. Conversely, rational characters detect every prime quotient.
-/

@[expose] public section

namespace ProCGroups.NormalSubgroups

open Duality FiniteGroupClass

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]

/-- If the ranks at all primes vanish, then every continuous homomorphism
to any discrete abelian group is trivial. -/
theorem subsingleton_of_forall_pRank_eq_zero (h : ∀ p : ℕ, p.Prime → pRank p G = 0)
    (A : Type*) [CommGroup A] [TopologicalSpace A] [DiscreteTopology A] :
    Subsingleton (G →ₜ* A) := by
  apply (subsingleton_iff_forall_eq (1 : G →ₜ* A)).mpr
  intro f
  let I := f.toMonoidHom.range
  have : Finite I := (isCompact_range f.continuous).finite_of_discrete
  rcases subsingleton_or_nontrivial I with hs | hn
  · ext x
    exact congrArg Subtype.val (Subsingleton.elim (⟨f x, x, rfl⟩ : I) 1)
  obtain ⟨N, hN, _, hQ⟩ := exists_simple_quotient I
  have hp : (Nat.card (I ⧸ N)).Prime := CommGroup.is_simple_iff_prime_card.mp hQ
  have : Fact (Nat.card (I ⧸ N)).Prime := ⟨hp⟩
  have hz := h _ hp
  rw [pRank_eq_of_card G (S := I ⧸ N) rfl, simpleRank_eq_zero_iff] at hz
  let q := ContinuousMonoidHom.quotientMk N
  have hq : Function.Surjective q := QuotientGroup.mk'_surjective N
  exact (hz ⟨q.comp (ContinuousMonoidHom.rangeRestrict f),
    hq.comp f.toMonoidHom.rangeRestrict_surjective⟩).elim

/-- H¹ for the trivial discrete module ℚ/ℤ in multiplicative notation.
Every one-cocycle is a character and the coboundary subgroup vanishes. -/
abbrev ContinuousH1RationalCircle (G : Type*) [Group G] [TopologicalSpace G] :=
  G →ₜ* RationalCircle

/-- **Ribes–Zalesskii, Exercise 8.2.8(2).** All prime ranks vanish if
and only if H¹ with trivial coefficients in discrete ℚ/ℤ vanishes. -/
theorem forall_pRank_eq_zero_iff_continuousH1 :
    (∀ p : ℕ, p.Prime → pRank p G = 0) ↔ Subsingleton (ContinuousH1RationalCircle G) := by
  refine ⟨fun h ↦ subsingleton_of_forall_pRank_eq_zero h _, ?_⟩
  intro h p hp
  have : Fact p.Prime := ⟨hp⟩
  have := isSimpleGroup_primeCyclic p
  apply (simpleRank_eq_zero_iff _).mpr
  rintro ⟨f, hf⟩
  obtain ⟨a, ha⟩ := exists_ne (1 : Multiplicative (ZMod p))
  obtain ⟨c, hc⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero
    (show Additive.ofMul a ≠ 0 from ha)
  let χ : Multiplicative (ZMod p) →ₜ* RationalCircle :=
    ⟨AddMonoidHom.toMultiplicativeRight c, continuous_of_discreteTopology⟩
  have hχ : χ a ≠ 1 := hc
  obtain ⟨x, hx⟩ := hf a
  have he : χ.comp f = 1 := h.elim _ _
  exact hχ (hx ▸ (show χ (f x) = 1 by
    change χ.comp f x = 1
    rw [he]
    rfl))

end ProCGroups.NormalSubgroups
