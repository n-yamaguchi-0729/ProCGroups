/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ProCGroups.Completion.AbstractHom

/-! # Continuous extension of characters of finite image -/

public section

open LocalClassFieldTheory

namespace ProCGroups.Abelian

variable {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [TopologicalSpace B]

/-- Finite-image characters factor continuously through any realization
of the abstract profinite completion. The codomain is given the discrete
topology, and no topology is required on `A`. -/
theorem exists_continuous_factor_of_completion
    (f : A →+ B) (e : AbstractProfiniteCompletion (Multiplicative A) ≃ₜ* Multiplicative B)
    (he : ∀ a : A, e (abstractProfiniteCompletionMapMonoidHom
      (Multiplicative A) (Multiplicative.ofAdd a)) = Multiplicative.ofAdd (f a))
    (χ : A →+ C) [Finite χ.range] :
    let _ : TopologicalSpace C := ⊥
    ∃ ψ : B →ₜ+ C, ψ.toAddMonoidHom.comp f = χ := by
  intro τ
  let : TopologicalSpace (Multiplicative χ.range) := ⊥
  have : DiscreteTopology (Multiplicative χ.range) := ⟨rfl⟩
  have : Finite (Multiplicative χ.range) :=
    Finite.of_injective Multiplicative.toAdd Multiplicative.toAdd.injective
  have : CompactSpace (Multiplicative χ.range) := ⟨Set.finite_univ.isCompact⟩
  let g := χ.rangeRestrict.toMultiplicative
  let h := abstractCompletionHom g
  let ψ : B →+ C :=
    χ.range.subtype.comp (h.toMonoidHom.comp e.symm.toMonoidHom).toAdditive
  have hc : Continuous ψ := by
    have hp : Continuous (fun z : Multiplicative χ.range ↦ z.toAdd.val) :=
      continuous_of_discreteTopology
    have hb : Continuous (Multiplicative.ofAdd : B → Multiplicative B) := continuous_id
    exact hp.comp (h.continuous.comp (e.symm.continuous.comp hb))
  refine ⟨⟨ψ, hc⟩, ?_⟩
  ext a
  change (abstractCompletionHom g (e.symm (Multiplicative.ofAdd (f a)))).toAdd.val = χ a
  rw [← he, ContinuousMulEquiv.symm_apply_apply, abstractCompletionHom_apply]
  rfl

end ProCGroups.Abelian
