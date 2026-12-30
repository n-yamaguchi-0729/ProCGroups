/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.ClosedShapiro.PrismContinuity
public import Nyll.GaloisCohomology.Topology.ContinuousTupleExactness

/-!
# Insertion at a variable vertex

To contract cochains with function-valued coefficients, choose one
vertex for each evaluation point and insert it at the beginning of
the tuple. The boundary identity can be checked after evaluation.
-/

@[expose] public section

noncomputable section

namespace ContinuousCohomology

open TopRep

universe u

namespace CoinducedContraction

variable {X J M B : Type*} {n : ℕ}

/-- Insert the vertex determined by the evaluation point in a continuous
function-valued tuple. -/
def insertVertex [TopologicalSpace X] [LocallyCompactSpace X]
    [TopologicalSpace J] [TopologicalSpace M]
    (p : X → J) (hp : Continuous p) (f : C(Fin (n + 2) → J, C(X, M))) :
    C(Fin (n + 1) → J, C(X, M)) :=
  ContinuousMap.curry
    (⟨fun t ↦ f (Tuple.prepend (p t.2) t.1) t.2, continuous_eval.comp
      ((f.continuous.comp
        (Tuple.continuous_prepend (hp.comp continuous_snd) continuous_fst)).prodMk
          continuous_snd)⟩ : C((Fin (n + 1) → J) × X, M))

variable [AddCommGroup B] [AddCommGroup M]

/-- An additive evaluation commutes with the alternating sum of faces. -/
theorem eval_faces (e : B →+ M) (c : (Fin n → J) → B) (a : Fin (n + 1) → J) :
    e (Tuple.faces c a) = Tuple.faces (e ∘ c) a := by
  simp only [Tuple.faces, map_sum, map_zsmul, Function.comp_apply]

/-- At each evaluation point a primitive is obtained by inserting a fixed vertex. -/
theorem eval_boundary (e : B →+ M) (x : J) (f : (Fin (n + 2) → J) → B)
    (b : (Fin (n + 1) → J) → B)
    (hb : ∀ a, e (b a) = e (f (Tuple.prepend x a)))
    (hc : ∀ a, Tuple.faces f a = 0) (a : Fin (n + 2) → J) :
    e (Tuple.faces b a) = e (f a) := by
  have he : e ∘ b = e ∘ (f ∘ Tuple.prepend x) := funext hb
  have hd := hc (Tuple.prepend x a)
  rw [Tuple.faces_prepend, sub_eq_zero] at hd
  rw [eval_faces, he, ← eval_faces]
  exact congrArg e hd.symm

end CoinducedContraction

end ContinuousCohomology
