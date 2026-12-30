/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.ArithmeticMixedFirstMap
public import Nyll.ProCGroups.Abelian.FirstQuotientGeometricKernel
public import Nyll.ProCGroups.Abelian.IntrinsicFirstQuotient

/-! # Geometric and arithmetic realization under an invertible target projection -/

public section

noncomputable section

open scoped IsMulCommutative

namespace ProCGroups.Abelian.MixedAbelianProSigma

universe u v

variable {P₁ P₂ Q : Type u} {Γ : Type v}
  [Group P₁] [TopologicalSpace P₁] [IsTopologicalGroup P₁]
  [Group P₂] [TopologicalSpace P₂] [IsTopologicalGroup P₂] [T2Space P₂]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q]
  [Group Γ] [TopologicalSpace Γ]
  (π₁ : P₁ →ₜ* Γ) (π₂ : P₂ →ₜ* Γ) (ρ : Q →ₜ* Γ) [CompactSpace π₂.toMonoidHom.ker]

/-- The arithmetic comparison element lifts along an invertible marked
projection. Its action cancels on the original geometric kernel. -/
theorem first_geometric_eq_and_inner_of_projection_equiv
    (s : P₂ →ₜ* Q) (hs : ∀ y, ρ (s y) = π₂ y)
    (S : P₂ ≃ₜ* Q) (hS : ∀ y, S y = s y)
    (e : ArithmeticFirstQuotient π₁.toMonoidHom.ker ≃ₜ*
      ArithmeticFirstQuotient π₂.toMonoidHom.ker)
    (he : ∀ g, arithmeticFirstProjection π₂ (e g) = arithmeticFirstProjection π₁ g)
    (T : P₁ → P₂) (δ : (arithmeticFirstProjection ρ).toMonoidHom.ker)
    (hδ : ∀ g, arithmeticFirstMk ρ.toMonoidHom.ker (s (T g)) =
      δ.val⁻¹ * firstMapOverBase π₂ ρ s hs (e (arithmeticFirstMk π₁.toMonoidHom.ker g)) * δ.val) :
    (∀ g : π₁.toMonoidHom.ker, arithmeticFirstMk π₂.toMonoidHom.ker (T g.val) =
      e (arithmeticFirstMk π₁.toMonoidHom.ker g.val)) ∧
    ∃ b : (arithmeticFirstProjection π₂).toMonoidHom.ker,
      ∀ g, arithmeticFirstMk π₂.toMonoidHom.ker (T g) =
        b.val⁻¹ * e (arithmeticFirstMk π₁.toMonoidHom.ker g) * b.val := by
  have hlabel (x) : ρ (S x) = π₂ x := (congrArg ρ (hS x)).trans (hs x)
  have hK : π₂.toMonoidHom.ker.map S.toMulEquiv.toMonoidHom = ρ.toMonoidHom.ker := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (hlabel x).trans hx
    · intro hy
      refine ⟨S.symm y, ?_, S.apply_symm_apply y⟩
      have h := hlabel (S.symm y)
      rw [S.apply_symm_apply] at h
      exact h.symm.trans hy
  let q := arithmeticFirstCongr π₂.toMonoidHom.ker ρ.toMonoidHom.ker S hK
  have hq (x) : q x = firstMapOverBase π₂ ρ s hs x := by
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (arithmeticFirstKernel π₂.toMonoidHom.ker) x
    exact congrArg (arithmeticFirstMk ρ.toMonoidHom.ker) (hS y)
  have hbase (x) : arithmeticFirstProjection ρ (q x) = arithmeticFirstProjection π₂ x := by
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (arithmeticFirstKernel π₂.toMonoidHom.ker) x
    exact hlabel y
  let b : (arithmeticFirstProjection π₂).toMonoidHom.ker := ⟨q.symm δ.val, by
    change arithmeticFirstProjection π₂ (q.symm δ.val) = 1
    rw [← hbase, q.apply_symm_apply]
    exact δ.property⟩
  have hb (g : P₁) : arithmeticFirstMk π₂.toMonoidHom.ker (T g) =
      b.val⁻¹ * e (arithmeticFirstMk π₁.toMonoidHom.ker g) * b.val := by
    apply q.injective
    rw [map_mul, map_mul, map_inv, show q b.val = δ.val from q.apply_symm_apply _,
      hq, hq, firstMapOverBase_apply_mk, hδ]
  refine ⟨?_, b, hb⟩
  intro g
  let y : (arithmeticFirstProjection π₂).toMonoidHom.ker :=
    ⟨e (arithmeticFirstMk π₁.toMonoidHom.ker g.val), (he _).trans g.property⟩
  have hc : y.val * b.val = b.val * y.val := congrArg Subtype.val (mul_comm y b)
  rw [hb]
  change b.val⁻¹ * y.val * b.val = y.val
  rw [mul_assoc, hc, inv_mul_cancel_left]

end ProCGroups.Abelian.MixedAbelianProSigma
