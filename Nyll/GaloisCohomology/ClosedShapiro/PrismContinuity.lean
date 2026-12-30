/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.ClosedShapiro.Prism
public import Mathlib.Topology.Algebra.Group.Basic

/-!
# Continuity of the prism

The induction permits a varying cochain so that prepending a
continuously varying first vertex preserves the induction hypothesis.
-/

@[expose] public section

noncomputable section

namespace ContinuousCohomology.Tuple

variable {X Y M : Type*} [AddCommGroup M] {n : ℕ}

variable [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace M]
  [IsTopologicalAddGroup M]
variable {T : Type*} [TopologicalSpace T]

/-- Prepending a varying vertex to a varying tuple is continuous. -/
theorem continuous_prepend {x : T → X} {a : T → Fin n → X} (hx : Continuous x)
    (ha : Continuous a) : Continuous (fun t ↦ prepend (x t) (a t)) := by
  apply continuous_pi
  intro i
  cases i using Fin.cases with
  | zero =>
    simp only [prepend, Fin.cons_zero]
    exact hx
  | succ j =>
    simp only [prepend, Fin.cons_succ]
    exact (continuous_apply j).comp ha

variable {f g : X → Y}

/-- Joint continuity of the prism with respect to cochain parameters and tuple. -/
theorem continuous_prism_family (hf : Continuous f) (hg : Continuous g)
    {c : T → (Fin (n + 1) → Y) → M} (hc : Continuous (Function.uncurry c))
    {a : T → Fin n → X} (ha : Continuous a) :
    Continuous (fun t ↦ prism f g (c t) (a t)) := by
  induction n with
  | zero =>
    simp only [prism]
    exact continuous_const
  | succ k ih =>
    have h₀ := hf.comp ((continuous_apply 0).comp ha)
    have h₁ : Continuous (fun t ↦ g ∘ a t) :=
      continuous_pi fun i ↦ hg.comp ((continuous_apply i).comp ha)
    simp only [prism]
    apply Continuous.sub
    · exact hc.comp (continuous_id.prodMk (continuous_prepend h₀ h₁))
    · exact ih (c := fun t ↦ c t ∘ prepend (f (a t 0)))
        (hc.comp (continuous_fst.prodMk (continuous_prepend (h₀.comp continuous_fst)
          continuous_snd))) (continuous_pi fun i ↦ (continuous_apply i.succ).comp ha)

/-- The prism of a continuous cochain is continuous. -/
theorem continuous_prism (hf : Continuous f) (hg : Continuous g)
    {c : (Fin (n + 1) → Y) → M} (hc : Continuous c) :
    Continuous (prism f g c) :=
  continuous_prism_family hf hg (c := fun _ ↦ c) (hc.comp continuous_snd) continuous_id

end ContinuousCohomology.Tuple
