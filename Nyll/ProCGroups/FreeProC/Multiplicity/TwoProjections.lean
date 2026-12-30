/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.Subdirect.QuotientGraphs

/-!
# Proper solutions with a specified finite projection

Simultaneous agreement in two targets defines a subgroup of the
product of the original groups. The two possible corrections to a
lift are expressed by images of kernels.
-/

@[expose] public section

namespace ProCGroups.FreeProC.Characterization

universe u

open Categorical

variable {G A B D : Type u} [Group G] [Group A] [Group B] [Group D]
    [TopologicalSpace G] [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace D]
    [T2Space B] [T2Space D]
    (φ : G →ₜ* B) (α : A →ₜ* B) (β : G →ₜ* D) (q : A →ₜ* D)

/-- The two compatibility relations have subdirect intersection as
soon as the two kernel images allow corrections in both directions. -/
theorem isClosedSubdirect_two_projections
    (hφ : Function.Surjective φ) (hα : Function.Surjective α)
    (hc : ∀ g a, φ g = α a → β g / q a ∈ α.toMonoidHom.ker.map q.toMonoidHom)
    (hk : α.toMonoidHom.ker.map q.toMonoidHom ≤ φ.toMonoidHom.ker.map β.toMonoidHom) :
    IsClosedSubdirect (FiberProduct.subgroup φ.toMonoidHom α.toMonoidHom ⊓
      FiberProduct.subgroup β.toMonoidHom q.toMonoidHom) := by
  constructor
  · exact (isClosedSubdirect_pullback φ α hφ hα).closed.inter
      (isClosed_eq (β.continuous.comp continuous_fst) (q.continuous.comp continuous_snd))
  · intro g
    obtain ⟨a, ha⟩ := hα (φ g)
    obtain ⟨k, hh, he⟩ := hc g a ha.symm
    change α k = 1 at hh
    change q k = _ at he
    refine ⟨k * a, show φ g = α (k * a) by rw [map_mul, hh, one_mul, ha], ?_⟩
    change β g = q (k * a)
    rw [map_mul, he, div_mul_cancel]
  · intro a
    obtain ⟨g, hg⟩ := hφ (α a)
    have hd := hk (hc g a hg)
    obtain ⟨k, hh, he⟩ := (φ.toMonoidHom.ker.map β.toMonoidHom).inv_mem hd
    change φ k = 1 at hh
    change β k = (β g / q a)⁻¹ at he
    refine ⟨k * g, show φ (k * g) = α a by rw [map_mul, hh, one_mul, hg], ?_⟩
    change β (k * g) = q a
    rw [map_mul, he, inv_div, div_mul_cancel]

/-- If the two maps from the covering group are jointly injective,
simultaneous agreement determines a proper solution. -/
theorem exists_proper_lift_two_projections [CompactSpace G] [CompactSpace A] [T2Space G]
    (hφ : Function.Surjective φ) (hα : Function.Surjective α)
    (hc : ∀ g a, φ g = α a → β g / q a ∈ α.toMonoidHom.ker.map q.toMonoidHom)
    (hk : α.toMonoidHom.ker.map q.toMonoidHom ≤ φ.toMonoidHom.ker.map β.toMonoidHom)
    (hi : q.toMonoidHom.ker ⊓ α.toMonoidHom.ker = ⊥) :
    ∃ ψ : G →ₜ* A, Function.Surjective ψ ∧ α.comp ψ = φ ∧ q.comp ψ = β := by
  have hd := isClosedSubdirect_two_projections φ α β q hφ hα hc hk
  obtain ⟨ψ, hs, he⟩ := hd.exists_graph (by
    apply le_bot_iff.mp
    intro a ha
    obtain ⟨ha₁, ha₂⟩ := Subgroup.mem_goursatSnd.mp ha
    change φ 1 = α a at ha₁
    change β 1 = q a at ha₂
    rw [map_one] at ha₁ ha₂
    exact hi.le ⟨ha₂.symm, ha₁.symm⟩)
  refine ⟨ψ, hs, ContinuousMonoidHom.ext fun g ↦ ?_, ContinuousMonoidHom.ext fun g ↦ ?_⟩
  · exact (show φ g = α (ψ g) from ((he g _).mpr rfl).1).symm
  · exact (show β g = q (ψ g) from ((he g _).mpr rfl).2).symm

end ProCGroups.FreeProC.Characterization
