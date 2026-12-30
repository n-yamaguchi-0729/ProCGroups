/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.FiniteQuotientDescent
public import Nyll.ProCGroups.FreeProC.Multiplicity.ChiefImages
public import Nyll.ProCGroups.FreeProC.Multiplicity.TwoProjections

/-!
# Projecting an embedding problem and lifting a detecting solution
-/

@[expose] public section

namespace ProCGroups.FreeProC.Characterization

open LocalWeight ProC

universe u

variable {G A B D : Type u} [Group G] [Group A] [Group B] [Group D]
    [TopologicalSpace G] [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace D]
    [T2Space B] [T2Space D]
    (φ : G →ₜ* B) (α : A →ₜ* B) (β : G →ₜ* D) (q : A →ₜ* D)

omit [T2Space D] in
/-- A quotient of the covering group gives a quotient of the base
by dividing the new covering group by the image of the kernel. -/
theorem exists_projected_epimorphism [CompactSpace A] (hα : Function.Surjective α)
    (hq : Function.Surjective q) {L : Subgroup D} [L.Normal]
    (hl : α.toMonoidHom.ker.map q.toMonoidHom ≤ L) :
    ∃ γ : B →ₜ* D ⧸ L, Function.Surjective γ ∧
      ∀ a, γ (α a) = QuotientGroup.mk' L (q a) := by
  let f := (ContinuousMonoidHom.quotientMk L).comp q
  have hk : α.toMonoidHom.ker ≤ f.toMonoidHom.ker := by
    intro a ha
    exact (QuotientGroup.eq_one_iff (q a)).mpr (hl ⟨a, ha, rfl⟩)
  obtain ⟨γ, he, _⟩ := Abelian.existsUnique_continuous_factor_of_ker_le α hα f hk
  have hc (a) : γ (α a) = QuotientGroup.mk' L (q a) := DFunLike.congr_fun he a
  refine ⟨γ, ?_, hc⟩
  intro z
  obtain ⟨a, rfl⟩ := ((QuotientGroup.mk'_surjective L).comp hq) z
  exact ⟨α a, hc a⟩

/-- For a chief kernel the only potential obstruction to a
proper lift of a projected solution is that it factors through the
original base. -/
theorem exists_proper_lift_of_detecting [CompactSpace G] [CompactSpace A] [T2Space G]
    (hφ : Function.Surjective φ) (hα : Function.Surjective α) (hβ : Function.Surjective β)
    (hs : IsChiefStep α.toMonoidHom.ker ⊥)
    (hi : q.toMonoidHom.ker ⊓ α.toMonoidHom.ker = ⊥)
    {L : Subgroup D} [L.Normal] (hl : α.toMonoidHom.ker.map q.toMonoidHom = L)
    (γ : B →ₜ* D ⧸ L) (he : ∀ a, γ (α a) = QuotientGroup.mk' L (q a))
    (hp : (ContinuousMonoidHom.quotientMk L).comp β = γ.comp φ)
    (hd : ¬φ.toMonoidHom.ker ≤ β.toMonoidHom.ker) :
    ∃ ψ : G →ₜ* A, Function.Surjective ψ ∧ α.comp ψ = φ ∧ q.comp ψ = β := by
  have hc (g a) (h : φ g = α a) : β g / q a ∈ α.toMonoidHom.ker.map q.toMonoidHom := by
    rw [hl]
    apply QuotientGroup.eq_iff_div_mem.mp
    exact (DFunLike.congr_fun hp g).trans ((congrArg γ h).trans (he a))
  apply exists_proper_lift_two_projections φ α β q hφ hα hc _ hi
  have : (φ.toMonoidHom.ker.map β.toMonoidHom).Normal :=
    Subgroup.Normal.map inferInstance β.toMonoidHom hβ
  apply Eq.ge
  apply (hs.map_of_inf_ker_eq_bot q.toMonoidHom hi).eq_of_nontrivial
  · rintro _ ⟨g, hg, rfl⟩
    have hm := hc g 1 ((show φ g = 1 from hg).trans (map_one α).symm)
    rwa [map_one, div_one] at hm
  · exact fun h ↦ hd ((Subgroup.map_eq_bot_iff _).mp h)

end ProCGroups.FreeProC.Characterization
