/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.Basic

/-!
# Interpolating finitely many prescribed generator values
-/

@[expose] public section

namespace ProCGroups.FreeProC

variable {X A : Type*} [TopologicalSpace X] [T1Space X] [ZeroDimensionalSpace X]
    [One A] [TopologicalSpace A]

/-- On a zero-dimensional Hausdorff space finitely many values can be
interpolated by a continuous function of finite range. -/
theorem exists_continuous_finite_range_eqOn (φ : X → A) {s : Set X} (hs : s.Finite) :
    ∃ ψ : X → A, Continuous ψ ∧ (Set.range ψ).Finite ∧ Set.EqOn ψ φ s := by
  classical
  induction s, hs using Set.Finite.induction_on with
  | empty =>
    exact ⟨fun _ ↦ 1, continuous_const, Set.finite_singleton 1 |>.subset
      (by rintro _ ⟨_, rfl⟩; exact rfl), fun _ hx ↦ False.elim hx⟩
  | @insert x s hx hs ih =>
    obtain ⟨f, hf, hfin, he⟩ := ih
    obtain ⟨U, hu, hxU, hUs⟩ := exists_isClopen_mem_of_isOpen hs.isClosed.isOpen_compl hx
    let ψ := U.piecewise (fun _ ↦ φ x) f
    have hc : Continuous ψ := by
      apply continuous_piecewise _ continuous_const.continuousOn hf.continuousOn
      rw [hu.frontier_eq]
      exact fun _ h ↦ False.elim h
    refine ⟨ψ, hc, (hfin.insert (φ x)).subset ?_, ?_⟩
    · rintro _ ⟨y, rfl⟩
      by_cases hy : y ∈ U
      · exact Or.inl (Set.piecewise_eq_of_mem _ _ _ hy)
      · exact Or.inr ⟨y, (Set.piecewise_eq_of_notMem _ _ _ hy).symm⟩
    · rintro y (rfl | hy)
      · exact Set.piecewise_eq_of_mem _ _ _ hxU
      · have hn : y ∉ U := fun h ↦ hUs h hy
        exact (Set.piecewise_eq_of_notMem _ _ _ hn).trans (he hy)

/-- Interpolation on a finite set of distinct points away from the
basepoint, with value one at the basepoint. -/
theorem exists_pointed_interpolation {I : Type*} [Finite I] (x₀ : X) (e : I ↪ X)
    (he : ∀ i, e i ≠ x₀) (φ : I → A) :
    ∃ ψ : X → A, Continuous ψ ∧ (Set.range ψ).Finite ∧ ψ x₀ = 1 ∧ ∀ i, ψ (e i) = φ i := by
  obtain ⟨ψ, hc, hf, h⟩ := exists_continuous_finite_range_eqOn (Function.extend e φ 1)
    ((Set.finite_range e).insert x₀)
  have hn : ¬ ∃ i, e i = x₀ := fun ⟨i, hi⟩ ↦ he i hi
  exact ⟨ψ, hc, hf, (h (Set.mem_insert _ _)).trans (Function.extend_apply' _ _ _ hn),
    fun i ↦ (h (Set.mem_insert_of_mem _ ⟨i, rfl⟩)).trans (e.injective.extend_apply φ 1 i)⟩

end ProCGroups.FreeProC
