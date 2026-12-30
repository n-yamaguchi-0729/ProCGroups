/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.DirectSystems.Representatives

/-!
# Universal property and uniqueness of direct limits

This formulation allows arbitrary comparison groups equipped with stage
homomorphisms. In particular it applies to a union of subgroups without
replacing that union by an isomorphic quotient.
-/

@[expose] public section

namespace ProCGroups.DirectSystems

open AddCommGroup.DirectLimit

universe u v w

variable {I : Type u} [Preorder I] {A : I → Type v} [∀ i, AddCommGroup (A i)]
  {B C : Type w} [AddCommGroup B] [AddCommGroup C]

/-- The elementwise universal property for a family of stage maps to a
given abelian group. -/
structure IsDirectLimit (f : ∀ i j, i ≤ j → A i →+ A j) (g : ∀ i, A i →+ B) : Prop where
  /-- Transition maps do not change the represented element. -/
  compatible : ∀ i j h x, g j (f i j h x) = g i x
  /-- Every compatible family into an abelian group factors uniquely. -/
  universal : ∀ {P : Type w} [AddCommGroup P] (k : ∀ i, A i →+ P),
    (∀ i j h x, k j (f i j h x) = k i x) →
    ∃! φ : B →+ P, ∀ i, φ.comp (g i) = k i

variable (f : ∀ i j, i ≤ j → A i →+ A j)

/-- **Ribes–Zalesskii, Proposition 1.2.1, existence.** Mathlib's abelian
group direct limit has the required universal property. -/
theorem isDirectLimit_of [DecidableEq I] : IsDirectLimit f (of A f) where
  compatible := fun _ _ h x ↦ of_f h x
  universal := fun k hk ↦ existsUnique_lift f k hk

namespace IsDirectLimit

variable {f} {g : ∀ i, A i →+ B} {k : ∀ i, A i →+ C}

/-- An endomorphism of a direct limit fixing every stage is the identity. -/
theorem endomorphism_eq_id (hg : IsDirectLimit f g) {φ : B →+ B}
    (h : ∀ i, φ.comp (g i) = g i) : φ = AddMonoidHom.id B :=
  (hg.universal g hg.compatible).unique h (fun _ ↦ rfl)

/-- **Ribes–Zalesskii, Proposition 1.2.1, uniqueness.** There is a unique
additive equivalence between two direct limits commuting with every
canonical homomorphism. -/
theorem existsUnique_equiv (hg : IsDirectLimit f g) (hk : IsDirectLimit f k) :
    ∃! e : B ≃+ C, ∀ i, e.toAddMonoidHom.comp (g i) = k i := by
  obtain ⟨φ, hφ, hu⟩ := hg.universal k hk.compatible
  obtain ⟨ψ, hψ, _⟩ := hk.universal g hg.compatible
  have h₁ : ψ.comp φ = AddMonoidHom.id B := by
    apply hg.endomorphism_eq_id
    intro i
    rw [AddMonoidHom.comp_assoc, hφ, hψ]
  have h₂ : φ.comp ψ = AddMonoidHom.id C := by
    apply hk.endomorphism_eq_id
    intro i
    rw [AddMonoidHom.comp_assoc, hψ, hφ]
  refine ⟨φ.toAddEquiv ψ h₁ h₂, hφ, fun e he ↦ ?_⟩
  exact AddEquiv.ext fun x ↦ DFunLike.congr_fun (hu e.toAddMonoidHom he) x

end IsDirectLimit

/-- For directed systems the universal property follows from coverage
and detection of zero at a later stage. -/
theorem isDirectLimit_of_representatives [IsDirectedOrder I] [Nonempty I]
    (g : ∀ i, A i →+ B) (hg : ∀ i j h x, g j (f i j h x) = g i x)
    (hs : ∀ b, ∃ i x, g i x = b)
    (hz : ∀ i x, g i x = 0 → ∃ (j : I) (h : i ≤ j), f i j h x = 0) :
    IsDirectLimit f g := by
  classical
  let φ := lift A f B g hg
  have hφ : Function.Bijective φ := by
    constructor
    · apply (injective_iff_map_eq_zero _).mpr
      intro a ha
      obtain ⟨i, x, rfl⟩ := exists_representative f a
      obtain ⟨j, h, he⟩ := hz i x ((lift_of B g hg i x).symm.trans ha)
      rw [← of_f h x, he, map_zero]
    · intro b
      obtain ⟨i, x, rfl⟩ := hs b
      exact ⟨of A f i x, lift_of B g hg i x⟩
  let e := AddEquiv.ofBijective φ hφ
  have he (i) (x) : e (of A f i x) = g i x := lift_of B g hg i x
  refine ⟨hg, fun {P} _ k hk ↦ ?_⟩
  let ψ := (lift A f P k hk).comp e.symm.toAddMonoidHom
  have hψ (i) : ψ.comp (g i) = k i := by
    apply AddMonoidHom.ext
    intro x
    change lift A f P k hk (e.symm (g i x)) = _
    rw [← he, e.symm_apply_apply, lift_of]
  refine ⟨ψ, hψ, fun θ hθ ↦ AddMonoidHom.ext fun b ↦ ?_⟩
  obtain ⟨i, x, rfl⟩ := hs b
  exact DFunLike.congr_fun ((hθ i).trans (hψ i).symm) x

end ProCGroups.DirectSystems
