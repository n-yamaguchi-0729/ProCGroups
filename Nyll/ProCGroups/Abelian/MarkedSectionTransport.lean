/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.SigmaCoverFrobenius

/-!
# Original sections and all open overgroups under the canonical first map

The completed intrinsic-first-quotient construction supplies the actual first
isomorphism from the marked mixed isomorphism. Its existing arithmetic
compatibility transports the original section. Every target open overgroup
comes from an original source open overgroup, whose restricted arithmetic
projection is surjective by the original section itself.

No independently supplied first isomorphism, compatibility square, subgroup
normality, or covering arithmetic-surjectivity premise is introduced.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.Abelian.MixedAbelianProSigma

universe u v

/-- The canonical first map induced by the original marked mixed
isomorphism transports the section and exhausts every target open overgroup.
The corresponding source cover is arithmetically surjective because it
contains the original section image. -/
theorem firstEquivOfMarked_section_open_overgroups
    {P P' : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [T2Space P] [CompactSpace P]
    [Group P'] [TopologicalSpace P'] [IsTopologicalGroup P']
    [T2Space P'] [CompactSpace P']
    {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
    (sigma : Set ℕ) (π : P →ₜ* Γ) (π' : P' →ₜ* Γ)
    [CompactSpace π.toMonoidHom.ker] [CompactSpace π'.toMonoidHom.ker]
    (Φ : ArithmeticQuotient sigma π.toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma π'.toMonoidHom.ker)
    (hΦ : ∀ g, arithmeticProjection sigma π' (Φ g) = arithmeticProjection sigma π g)
    (s : Γ →ₜ* ArithmeticFirstQuotient π.toMonoidHom.ker)
    (hs : ∀ γ : Γ, arithmeticFirstProjection π (s γ) = γ) :
    let I := firstEquivOfMarked sigma π π' Φ hΦ
    let s' := (ContinuousMonoidHom.toContinuousMonoidHom I).comp s
    (∀ γ : Γ, arithmeticFirstProjection π' (s' γ) = γ) ∧
      ∀ H' : OpenSubgroup (ArithmeticFirstQuotient π'.toMonoidHom.ker),
        s'.toMonoidHom.range ≤ H'.toSubgroup →
        ∃ H : OpenSubgroup (ArithmeticFirstQuotient π.toMonoidHom.ker),
          s.toMonoidHom.range ≤ H.toSubgroup ∧
          Function.Surjective
            ((arithmeticFirstProjection π).toMonoidHom.comp H.toSubgroup.subtype) ∧
          transportFirstOpenSubgroup sigma π π' Φ hΦ H = H' := by
  intro I s'
  constructor
  · intro γ
    exact (firstEquivOfMarked_over_base sigma π π' Φ hΦ (s γ)).trans (hs γ)
  · intro H' hH'
    let H := H'.comap I.toMulEquiv.toMonoidHom I.continuous_toFun
    have hH : s.toMonoidHom.range ≤ H.toSubgroup := by
      rintro a ⟨γ, rfl⟩
      change I (s γ) ∈ H'
      exact hH' ⟨γ, rfl⟩
    refine ⟨H, hH, ?_, ?_⟩
    · intro γ
      refine ⟨⟨s γ, hH ⟨γ, rfl⟩⟩, ?_⟩
      exact hs γ
    · apply SetLike.ext
      intro a
      change I (I.symm a) ∈ H' ↔ a ∈ H'
      rw [I.apply_symm_apply]

end ProCGroups.Abelian.MixedAbelianProSigma
