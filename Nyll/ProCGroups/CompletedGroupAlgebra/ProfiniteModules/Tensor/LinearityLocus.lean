/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Tensor.EventualImage
public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.LinearFiniteStageFactorization

/-!
# Openness of simultaneous scalar identities

For a map to a discrete module over a compact ring, the set of input
points at which the map preserves all scalar multiples is open. This
allows linear factorization without surjective transition maps.
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace TensorLimit

/-- Equality of two continuous discrete-valued functions uniformly on
a compact parameter is an open condition. -/
theorem isOpen_forall_eq {R X N : Type*}
    [TopologicalSpace R] [CompactSpace R] [TopologicalSpace X]
    [TopologicalSpace N] [DiscreteTopology N] {f g : R × X → N}
    (hf : Continuous f) (hg : Continuous g) :
    IsOpen {x | ∀ r, f (r, x) = g (r, x)} := by
  let H := {p : R × X | f p ≠ g p}
  have hc : IsClosed H :=
    (isClosed_discrete {q : N × N | q.1 ≠ q.2}).preimage (hf.prodMk hg)
  have he : {x | ∀ r, f (r, x) = g (r, x)} = (Prod.snd '' H)ᶜ := by
    ext x
    constructor
    · rintro hx ⟨⟨r, y⟩, h, rfl⟩
      exact h (hx r)
    · intro hx r
      by_contra h
      exact hx ⟨(r, x), h, rfl⟩
  rw [he]
  exact (isClosedMap_snd_of_compactSpace H hc).isOpen_compl

/-- Openness of the simultaneous linearity equations. -/
theorem isOpen_linear_locus {R X N : Type*} [Ring R] [TopologicalSpace R] [CompactSpace R]
    [TopologicalSpace X] [AddCommGroup X] [Module R X] [ContinuousSMul R X]
    [TopologicalSpace N] [DiscreteTopology N] [AddCommGroup N] [Module R N]
    [ContinuousSMul R N] {f : X → N} (hf : Continuous f) :
    IsOpen {x | ∀ r : R, f (r • x) = r • f x} :=
  isOpen_forall_eq (f := fun p : R × X ↦ f (p.1 • p.2)) (g := fun p ↦ p.1 • f p.2)
    (hf.comp continuous_smul) (continuous_fst.smul (hf.comp continuous_snd))

end TensorLimit

end CompletedGroupAlgebra
