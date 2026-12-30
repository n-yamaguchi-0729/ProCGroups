/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ProCGroups.Abelian.AbelianModPowerAction
public import Nyll.ProCGroups.Abelian.PrimeToPowerQuotient
public import Mathlib.Algebra.Group.Conj

/-! # Transporting bounds on invariant characters

Elements which are conjugate in a common acting group give equivalent
actions. On finite quotients modulo powers, such an equivalence transports
bounds on the exponents of invariant characters.
-/

@[expose] public section

namespace ProCGroups.Abelian

/-- Conjugate elements in a common acting group induce equivalent
automorphisms on any pair of identified modules. -/
theorem exists_equiv_of_conjugate_actions {G M A B : Type*} [Group G] [Group M]
    [Group A] [Group B] (ρ : G →* MulAut M)
    {g h : G} (hc : IsConj g h) (F : MulAut A) (F' : MulAut B)
    (e : A ≃* M) (e' : B ≃* M)
    (he : ∀ a, e (F a) = ρ g (e a)) (he' : ∀ b, e' (F' b) = ρ h (e' b)) :
    ∃ t : A ≃* B, ∀ a, t (F a) = F' (t a) := by
  obtain ⟨c, hcg⟩ := isConj_iff.mp hc
  have hcomm : h * c = c * g := by rw [← hcg, inv_mul_cancel_right]
  refine ⟨(e.trans (ρ c)).trans e'.symm, fun a ↦ ?_⟩
  change e'.symm (ρ c (e (F a))) = F' (e'.symm (ρ c (e a)))
  apply e'.injective
  rw [e'.apply_symm_apply, he, he', e'.apply_symm_apply, ← MulAut.mul_apply,
    ← MulAut.mul_apply, ← map_mul, ← map_mul, hcomm]

section

variable {A B : Type*} [CommGroup A] [CommGroup B] [TopologicalSpace A]
    [IsTopologicalGroup A] [CompactSpace A] [T2Space A]

/-- Transfer a bound for invariant continuous characters killed by `n`
from `A` to `B`, using only an equivariant comparison modulo `n`-th powers.
This allows the base point used to establish the bound to be fixed while
the finite quotient varies with `n`. -/
theorem invariant_character_bound_of_powerQuotientAction_equiv
    (n m : ℕ) [Finite (A ⧸ (powMonoidHom (α := A) n).range)]
    (F : MulAut A) (F' : MulAut B)
    (e : (A ⧸ (powMonoidHom (α := A) n).range) ≃*
      (B ⧸ (powMonoidHom (α := B) n).range))
    (he : ∀ a, e (powerQuotientAction n F a) = powerQuotientAction n F' (e a))
    {T : Type*} [CommGroup T] [TopologicalSpace T]
    (h : ∀ χ : A →ₜ* T, (∀ a, χ a ^ n = 1) → (∀ a, χ (F a) = χ a) →
      ∀ a, χ a ^ m = 1)
    (ψ : B →* T) (hn : ∀ b, ψ b ^ n = 1) (hψ : ∀ b, ψ (F' b) = ψ b) :
    ∀ b, ψ b ^ m = 1 := by
  let P := (powMonoidHom (α := A) n).range
  let Q := (powMonoidHom (α := B) n).range
  have : IsClosed (P : Set A) := isClosed_powMonoidHom_range_of_compact _ _
  have : T2Space (A ⧸ P) := QuotientGroup.instT2Space
  have : DiscreteTopology (A ⧸ P) :=
    DiscreteTopology.of_finite_of_isClosed_singleton fun _ ↦ isClosed_singleton
  let f := QuotientGroup.lift Q ψ (by
    rintro _ ⟨b, rfl⟩
    change ψ (b ^ n) = 1
    rw [map_pow, hn])
  let χ : A →ₜ* T :=
    ⟨(f.comp e.toMonoidHom).comp (QuotientGroup.mk' P),
      (continuous_of_discreteTopology (f := f.comp e.toMonoidHom)).comp
        QuotientGroup.continuous_mk⟩
  have hχ (a : A) : χ a ^ n = 1 := by
    change f (e (QuotientGroup.mk' P a)) ^ n = 1
    obtain ⟨b, hb⟩ := QuotientGroup.mk'_surjective Q (e (QuotientGroup.mk' P a))
    rw [← hb]
    exact hn b
  have hF (a : A) : χ (F a) = χ a := by
    change f (e (powerQuotientAction n F (QuotientGroup.mk' P a))) =
      f (e (QuotientGroup.mk' P a))
    rw [he]
    obtain ⟨b, hb⟩ := QuotientGroup.mk'_surjective Q (e (QuotientGroup.mk' P a))
    rw [← hb]
    exact hψ b
  intro b
  obtain ⟨x, hx⟩ := e.surjective (QuotientGroup.mk' Q b)
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective P x
  have hm := h χ hχ hF a
  change f (e (QuotientGroup.mk' P a)) ^ m = 1 at hm
  rw [hx] at hm
  exact hm

/-- To bound all primary invariant characters by `ℓ^k`, it is enough to
test characters of exponent dividing `ℓ^(k+1)`. -/
theorem primary_character_bound_of_successor {T : Type*} [CommGroup T]
    (F : MulAut B) (ℓ k : ℕ)
    (h : ∀ ψ : B →* T, (∀ b, ψ b ^ ℓ ^ (k + 1) = 1) → (∀ b, ψ (F b) = ψ b) →
      ∀ b, ψ b ^ ℓ ^ k = 1)
    (ψ : B →* T) (hψ : ∀ b, ψ (F b) = ψ b) (m : ℕ)
    (hm : ∀ b, ψ b ^ ℓ ^ m = 1) : ∀ b, ψ b ^ ℓ ^ k = 1 := by
  induction m generalizing ψ with
  | zero =>
    intro b
    have hb : ψ b = 1 := by simpa only [pow_zero, pow_one] using hm b
    rw [hb, one_pow]
  | succ m ih =>
    have hp := ih (ψ ^ ℓ) (fun b ↦ by rw [MonoidHom.pow_apply, hψ, MonoidHom.pow_apply])
      (fun b ↦ by rw [MonoidHom.pow_apply, ← pow_mul, ← pow_succ']; exact hm b)
    apply h ψ _ hψ
    intro b
    rw [pow_succ', pow_mul]
    exact hp b

end

/-- A bound at the successor exponent for the invariant characters of
one automorphism. -/
def InvariantPowerBound (A : Type*) [CommGroup A] [TopologicalSpace A]
    {B : Type*} [CommGroup B] [TopologicalSpace B] (F : MulAut B) (ℓ s : ℕ) : Prop :=
  ∀ χ : B →ₜ* A, (∀ b, χ b ^ ℓ ^ (s + 1) = 1) → (∀ b, χ (F b) = χ b) →
    ∀ b, χ b ^ ℓ ^ s = 1

/-- If two actions agree up to conjugacy in one common finite quotient
modulo `ℓ^(s+1)`, a bound by `ℓ^s` on invariant characters transfers
to all primary invariant characters of the second group. -/
theorem InvariantPowerBound.of_common_finite_action
    {A : Type*} [CommGroup A] [TopologicalSpace A]
    {B C : Type*} [CommGroup B] [TopologicalSpace B] [IsTopologicalGroup B]
    [CompactSpace B] [T2Space B] [CommGroup C]
    (F : MulAut B) (F' : MulAut C) (ℓ s : ℕ) (h : InvariantPowerBound A F ℓ s)
    {M Q : Type*} [Group M] [Finite M] [Group Q] (ρ : Q →* MulAut M)
    {g g' : Q} (hc : IsConj g g')
    (e : (B ⧸ (powMonoidHom (α := B) (ℓ ^ (s + 1))).range) ≃* M)
    (e' : (C ⧸ (powMonoidHom (α := C) (ℓ ^ (s + 1))).range) ≃* M)
    (he : ∀ x, e (powerQuotientAction (ℓ ^ (s + 1)) F x) = ρ g (e x))
    (he' : ∀ x, e' (powerQuotientAction (ℓ ^ (s + 1)) F' x) = ρ g' (e' x))
    (χ : C →* A) (hχ : ∀ a, χ (F' a) = χ a)
    (m : ℕ) (hm : ∀ a, χ a ^ ℓ ^ m = 1) : ∀ a, χ a ^ ℓ ^ s = 1 := by
  have : Finite (B ⧸ (powMonoidHom (α := B) (ℓ ^ (s + 1))).range) :=
    Finite.of_injective e e.injective
  obtain ⟨t, ht⟩ := exists_equiv_of_conjugate_actions ρ hc _ _ e e' he he'
  exact primary_character_bound_of_successor F' ℓ s
    (invariant_character_bound_of_powerQuotientAction_equiv _ _ F F' t ht h) χ hχ m hm

end ProCGroups.Abelian
