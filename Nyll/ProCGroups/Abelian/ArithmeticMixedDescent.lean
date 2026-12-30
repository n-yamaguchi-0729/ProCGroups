/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.ArithmeticMixedCongr
public import Nyll.ProCGroups.Abelian.FiniteQuotientDescent
public import Nyll.ProCGroups.Abelian.SigmaMixedQuotientTransitivity

/-! # Descending marked mixed homomorphisms through surjective maps -/

public section

noncomputable section

namespace ProCGroups.Abelian.MixedAbelianProSigma

universe u v

variable {P Q T : Type u}
  [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q]
  [Group T] [TopologicalSpace T] [IsTopologicalGroup T] [T2Space T]
  [CompactSpace T] [TotallyDisconnectedSpace T]
  {Γ : Type v} [Group Γ] [TopologicalSpace Γ] [T2Space Γ]
  (sigma : Set ℕ) (π : P →ₜ* Γ) (ρ : Q →ₜ* Γ) (τ : T →ₜ* Γ)
  [CompactSpace π.toMonoidHom.ker] [CompactSpace ρ.toMonoidHom.ker]
  [CompactSpace τ.toMonoidHom.ker]

omit [T2Space Q] in
/-- An arithmetic map to a mixed quotient over the same base kills the
geometric mixed kernel of its source. -/
theorem arithmeticKernel_le_ker_to_arithmeticQuotient
    (f : Q →ₜ* ArithmeticQuotient sigma τ.toMonoidHom.ker)
    (hf : ∀ x, arithmeticProjection sigma τ (f x) = ρ x) :
    arithmeticKernel sigma ρ.toMonoidHom.ker ≤ f.toMonoidHom.ker := by
  let m := arithmeticMk sigma τ.toMonoidHom.ker
  let t := arithmeticProjection sigma τ
  have hm : Function.Surjective m :=
    QuotientGroup.mk'_surjective (arithmeticKernel sigma τ.toMonoidHom.ker)
  have hk : m.ker ≤ arithmeticKernel sigma τ.toMonoidHom.ker :=
    fun x hx => (QuotientGroup.eq_one_iff x).mp hx
  have h := arithmeticKernel_eq_comap_of_ker_le_mixedKernel
    sigma τ t m hm (fun _ => rfl) hk
  intro x hx
  have hfx : f x ∈ arithmeticKernel sigma t.toMonoidHom.ker :=
    arithmeticKernel_le_comap_of_comm sigma ρ t f (ContinuousMonoidHom.id Γ) hf hx
  obtain ⟨y, hy⟩ := hm (f x)
  have hy' : y ∈ arithmeticKernel sigma τ.toMonoidHom.ker :=
    h.ge (show m y ∈ arithmeticKernel sigma t.toMonoidHom.ker from hy.symm ▸ hfx)
  exact hy.symm.trans ((QuotientGroup.eq_one_iff y).mpr hy')

/-- To descend a marked mixed homomorphism, it suffices to kill the kernel of the
original surjection on representatives. The resulting map acts on the same mixed
quotient of the target of the surjection. -/
theorem exists_arithmeticMap_factor_of_ker_le
    (s : P →ₜ* Q) (hs : Function.Surjective s) (hbase : ∀ x, ρ (s x) = π x)
    (r : ArithmeticQuotient sigma π.toMonoidHom.ker →ₜ*
      ArithmeticQuotient sigma τ.toMonoidHom.ker)
    (hr : ∀ z, arithmeticProjection sigma τ (r z) = arithmeticProjection sigma π z)
    (hk : s.toMonoidHom.ker ≤
      (r.comp (arithmeticMk sigma π.toMonoidHom.ker)).toMonoidHom.ker) :
    ∃ R : ArithmeticQuotient sigma ρ.toMonoidHom.ker →ₜ*
        ArithmeticQuotient sigma τ.toMonoidHom.ker,
      (∀ z, R (arithmeticMap sigma π ρ s (ContinuousMonoidHom.id Γ) hbase z) = r z) ∧
      ∀ z, arithmeticProjection sigma τ (R z) = arithmeticProjection sigma ρ z := by
  obtain ⟨f, hf, -⟩ := existsUnique_continuous_factor_of_ker_le s hs
    (r.comp (arithmeticMk sigma π.toMonoidHom.ker)) hk
  have hrep (x : P) : f (s x) = r (arithmeticMk sigma π.toMonoidHom.ker x) :=
    DFunLike.congr_fun hf x
  have hb (y : Q) : arithmeticProjection sigma τ (f y) = ρ y := by
    obtain ⟨x, rfl⟩ := hs y
    rw [hrep, hr, hbase]
    rfl
  let R := QuotientGroup.liftₜ (arithmeticKernel sigma ρ.toMonoidHom.ker) f
    (arithmeticKernel_le_ker_to_arithmeticQuotient sigma ρ τ f hb)
  refine ⟨R, ?_, ?_⟩
  · intro z
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective
      (arithmeticKernel sigma π.toMonoidHom.ker) z
    exact hrep x
  · intro z
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective
      (arithmeticKernel sigma ρ.toMonoidHom.ker) z
    exact hb y

end ProCGroups.Abelian.MixedAbelianProSigma
