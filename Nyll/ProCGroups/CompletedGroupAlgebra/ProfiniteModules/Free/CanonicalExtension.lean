/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Free.CanonicalModule
public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Free.Generators
public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Free.Separation

/-!
# Existence and uniqueness of free profinite modules

This gives the universal property in the two cases of Ribes–Zalesskii,
Proposition 5.2.2, its uniqueness statement, and the embedding of the
generating space over a nontrivial ring.
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace FreeModule

variable (R : Type*) [Ring R] [TopologicalSpace R] [IsTopologicalRing R]
  {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X]
  (Z : Set X)

variable {N : Type*} [AddCommGroup N] [Module R N] [TopologicalSpace N]

/-- Two continuous linear maps out of the canonical free module agree if
they agree on generators. -/
theorem generator_ext [T2Space N] {f g : On R Z →L[R] N}
    (h : ∀ x, f (generator R Z x) = g (generator R Z x)) : f = g :=
  ext_of_dense (dense_span_generator R Z) h

variable [CompactSpace R]
variable [IsTopologicalAddGroup N] [ContinuousSMul R N] [CompactSpace N] [T2Space N]
  [TotallyDisconnectedSpace N]

/-- The extension and uniqueness property of the canonical free profinite
module with prescribed vanishing set. -/
theorem hasLiftTo_generator : HasLiftTo R Z (generator R Z) N :=
  hasLiftTo_presentedBasis R (ProCGroups.InverseSystems.discreteQuotientSystem X) Z
    (ProCGroups.InverseSystems.homeomorph_inverseLimit_discreteQuotientSystem X)

/-- Extend any continuous map vanishing on the designated subset. -/
def lift (f : X → N) (hf : Continuous f) (hz : ∀ x ∈ Z, f x = 0) : On R Z →L[R] N :=
  (hasLiftTo_generator R Z).lift f hf hz

/-- The extension sends each generator to its prescribed value. -/
theorem lift_generator (f : X → N) (hf : Continuous f) (hz : ∀ x ∈ Z, f x = 0) (x : X) :
    lift R Z f hf hz (generator R Z x) = f x :=
  (hasLiftTo_generator R Z).lift_apply f hf hz x

/-- Every continuous map to a profinite module extends uniquely from the
unpointed generators. -/
theorem existsUnique_unpointed (f : X → N) (hf : Continuous f) :
    ∃! F : On R (∅ : Set X) →L[R] N, ∀ x, F (generator R ∅ x) = f x :=
  hasLiftTo_empty_iff.mp (hasLiftTo_generator R ∅) f hf

/-- Every pointed continuous map extends uniquely from the pointed generators. -/
theorem existsUnique_pointed (p : X) (f : X → N) (hf : Continuous f) (hp : f p = 0) :
    ∃! F : On R {p} →L[R] N, ∀ x, F (generator R {p} x) = f x :=
  (hasLiftTo_singleton_iff p).mp (hasLiftTo_generator R {p}) f hf hp

variable [T2Space R] [TotallyDisconnectedSpace R]

/-- Any other solution of the universal property is uniquely isomorphic to
the canonical one, in any universe. -/
theorem existsUnique_canonical_equiv {ι : X → N} (hc : Continuous ι) (hz : ∀ x ∈ Z, ι x = 0)
    (hn : HasLiftTo R Z ι N) (hf : HasLiftTo R Z ι (On R Z)) :
    ∃! e : On R Z ≃L[R] N, ∀ x, e (generator R Z x) = ι x :=
  existsUnique_equiv (continuous_generator R Z) hc (fun _ hx ↦ generator_zero R Z hx) hz
    (hasLiftTo_generator R Z) hn (hasLiftTo_generator R Z) hf

/-- Over nontrivial coefficients the unpointed and pointed generator maps
are topological embeddings. -/
theorem isEmbedding_generator [Nontrivial R] (hs : Z.Subsingleton) :
    Topology.IsEmbedding (generator R Z) :=
  ((continuous_generator R Z).isClosedEmbedding
    ((hasLiftTo_generator R Z (N := R)).injective hs)).isEmbedding

end FreeModule

end CompletedGroupAlgebra
