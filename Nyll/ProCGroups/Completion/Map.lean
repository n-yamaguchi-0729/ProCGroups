/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Completion.ContinuousHom
public import Nyll.ProCGroups.Completion.FormationCompletion

/-!
# The map on pro-C completions

A continuous homomorphism in the two full pro-C topologies gives a
unique map on completions. This construction preserves compositions.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.Completion

open FiniteGroupClass ProC

universe u

variable {C : FiniteGroupClass.{u}} (hC : C.Formation) {G H : Type u} [Group G] [Group H]

/-- Continuous homomorphisms out of a completion agree as soon as they
agree on the canonical image of the abstract group. -/
theorem hom_ext {A : Type*} [Monoid A] [TopologicalSpace A] [T2Space A]
    {F F' : proCCompletion C hC G →ₜ* A}
    (h : ∀ x, F (canonicalHom hC G x) = F' (canonicalHom hC G x)) : F = F' :=
  DFunLike.ext F F' <| congrFun
    ((denseRange_canonicalHom hC G).equalizer F.continuous F'.continuous (funext h))

/-- The induced map on pro-\(C\) completions. -/
def completionMap (f : G →* H)
    (hf : @Continuous G H (proCTopology hC G) (proCTopology hC H) f) :
    proCCompletion C hC G →ₜ* proCCompletion C hC H :=
  extend hC (proCCompletion C hC H).property ((canonicalHom hC H).comp f)
    ((continuous_induced_rng (g := f) (f := canonicalHom hC H)).mp hf)

/-- Naturality of the canonical maps into the two completions. -/
@[simp]
theorem completionMap_apply (f : G →* H)
    (hf : @Continuous G H (proCTopology hC G) (proCTopology hC H) f) (x : G) :
    completionMap hC f hf (canonicalHom hC G x) = canonicalHom hC H (f x) :=
  extend_apply hC _ _ _ x

/-- The completion of an identity map is the identity. -/
theorem completionMap_id (G : Type u) [Group G] :
    completionMap hC (MonoidHom.id G) (@continuous_id G (proCTopology hC G)) =
      ContinuousMonoidHom.id (proCCompletion C hC G) :=
  hom_ext hC fun x ↦ completionMap_apply hC (MonoidHom.id G)
    (@continuous_id G (proCTopology hC G)) x

/-- Composition commutes with completion. -/
theorem completionMap_comp {K : Type u} [Group K] (g : H →* K) (f : G →* H)
    (hg : @Continuous H K (proCTopology hC H) (proCTopology hC K) g)
    (hf : @Continuous G H (proCTopology hC G) (proCTopology hC H) f) :
    completionMap hC (g.comp f)
      (@Continuous.comp G H K (proCTopology hC G) (proCTopology hC H)
        (proCTopology hC K) f g hg hf) =
      (completionMap hC g hg).comp (completionMap hC f hf) := by
  apply hom_ext hC
  intro x
  rw [completionMap_apply]
  exact ((congrArg (completionMap hC g hg) (completionMap_apply hC f hf x)).trans
    (completionMap_apply hC g hg (f x))).symm

end ProCGroups.Completion
