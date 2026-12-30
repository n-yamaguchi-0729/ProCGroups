/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.PrimaryQuotientSplitting

/-!
# The product of the actual primary quotients of a profinite abelian group

The canonical map is injective by primary detection. The primary and
prime-to-primary splitting lifts any single coordinate. Products of such lifts
supply all finite collections of coordinates, and compactness gives surjectivity.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.ProC

universe u

local instance primeFact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
attribute [local instance] proCResidualCore_isClosed

variable (A : Type u) [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]

/-- The carrier of the actual maximal pro-(p) quotient for a bundled prime. -/
abbrev PrimaryQuotient (p : Nat.Primes) :=
  A ⧸ proCResidualCore (FiniteGroupClass.pGroup p.val) A

/-- The canonical continuous map to the product of all primary quotients. -/
def primaryQuotientProduct : A →ₜ* (∀ p : Nat.Primes, PrimaryQuotient A p) where
  toFun a p := QuotientGroup.mk' (proCResidualCore (FiniteGroupClass.pGroup p.val) A) a
  map_one' := funext fun _ => map_one _
  map_mul' a b := funext fun _ => map_mul _ a b
  continuous_toFun := continuous_pi fun _ => QuotientGroup.continuous_mk

variable [CompactSpace A] [T2Space A] [TotallyDisconnectedSpace A]

private def liftPrimary (p : Nat.Primes) (a : PrimaryQuotient A p) : A :=
  (primaryQuotientPairEquiv p.val A).symm (a, 1)

private theorem primaryQuotientProduct_lift (p q : Nat.Primes) (a : PrimaryQuotient A p) :
    primaryQuotientProduct A (liftPrimary A p a) q = if h : p = q then h ▸ a else 1 := by
  classical
  have hpair : primaryQuotientPair p.val A (liftPrimary A p a) = (a, 1) :=
    (primaryQuotientPairEquiv p.val A).apply_symm_apply (a, 1)
  by_cases h : p = q
  · subst q
    rw [dite_eq_left rfl]
    exact congrArg Prod.fst hpair
  · rw [dite_eq_right h]
    have hb := congrArg Prod.snd hpair
    change QuotientGroup.mk'
      (proCResidualCore (FiniteGroupClass.sigmaGroup ({p.val}ᶜ : Set ℕ)) A)
      (liftPrimary A p a) = 1 at hb
    have hclass : ∀ {Q : Type u} [Group Q],
        FiniteGroupClass.pGroup q.val Q →
          FiniteGroupClass.sigmaGroup ({p.val}ᶜ : Set ℕ) Q := by
      intro Q _ hQ
      have : Finite Q := hQ.1
      obtain ⟨n, hn⟩ := hQ.2.exists_card_eq
      refine ⟨hQ.1, ?_⟩
      rw [hn]
      apply FiniteGroupClass.IsSigmaNumber.prime_pow_of_mem
      · exact fun he => h (Subtype.ext (Set.mem_singleton_iff.mp he).symm)
      · exact q.property
    exact (QuotientGroup.eq_one_iff _).mpr
      (proCResidualCore_antitone hclass ((QuotientGroup.eq_one_iff _).mp hb))

/-- Every tuple of elements in the actual primary quotients has a common lift. -/
theorem primaryQuotientProduct_surjective :
    Function.Surjective (primaryQuotientProduct A) := by
  classical
  have hdense : Dense (Set.range (primaryQuotientProduct A)) := by
    apply dense_iff_inter_open.mpr
    intro U hU hUne
    obtain ⟨a, ha⟩ := hUne
    obtain ⟨I, V, hV, hVU⟩ := isOpen_pi_iff.mp hU a ha
    let b : A := ∏ p ∈ I, liftPrimary A p (a p)
    refine ⟨primaryQuotientProduct A b, hVU ?_, ⟨b, rfl⟩⟩
    intro q hq
    have heval : primaryQuotientProduct A b q = a q := by
      change (Pi.evalMonoidHom _ q) (primaryQuotientProduct A b) = a q
      change ((Pi.evalMonoidHom _ q).comp (primaryQuotientProduct A).toMonoidHom) b = a q
      rw [show b = ∏ p ∈ I, liftPrimary A p (a p) from rfl, map_prod]
      rw [Finset.prod_eq_single_of_mem q hq]
      · exact (primaryQuotientProduct_lift A q q (a q)).trans (dite_eq_left rfl)
      · intro p _ hp
        exact (primaryQuotientProduct_lift A p q (a p)).trans (dite_eq_right hp)
    exact heval.symm ▸ (hV q hq).2
  have hclosed : IsClosed (Set.range (primaryQuotientProduct A)) :=
    ContinuousMonoidHom.isClosed_range (primaryQuotientProduct A)
  intro a
  have ha := hdense a
  rw [hclosed.closure_eq] at ha
  exact ha

/-- The full profinite abelian group is the product of its actual maximal
pro-(p) quotients, with the canonical quotient map in each coordinate. -/
def primaryQuotientProductEquiv : A ≃ₜ* (∀ p : Nat.Primes, PrimaryQuotient A p) :=
  ProCGroups.ContinuousMulEquiv.ofBijectiveCompactToT2
    (primaryQuotientProduct A).toMonoidHom (primaryQuotientProduct A).continuous
    ⟨(injective_iff_map_eq_one (primaryQuotientProduct A)).mpr (fun a h =>
      eq_one_of_forall_primaryQuotient a fun p hp =>
        congrFun h (⟨p, hp.out⟩ : Nat.Primes)), primaryQuotientProduct_surjective A⟩

@[simp] theorem primaryQuotientProductEquiv_apply (a : A) (p : Nat.Primes) :
    primaryQuotientProductEquiv A a p =
      QuotientGroup.mk' (proCResidualCore (FiniteGroupClass.pGroup p.val) A) a := rfl

end ProCGroups.ProC
