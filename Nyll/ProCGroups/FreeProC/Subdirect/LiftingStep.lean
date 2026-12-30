/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.Subdirect.QuotientGraphs
public import Nyll.ProCGroups.Topologies.QuotientMaps

/-!
# Refining the right kernel by solving an embedding problem
-/

@[expose] public section

namespace ProCGroups.FreeProC.Characterization

open Categorical

universe u

/-- All prescribed epimorphisms from `G` have a proper solution for
the given covering map. -/
def HasProperLifts (G : Type u) [Group G] [TopologicalSpace G]
    {A B : Type u} [Group A] [Group B] [TopologicalSpace A] [TopologicalSpace B]
    (α : A →ₜ* B) : Prop :=
  ∀ φ : G →ₜ* B, Function.Surjective φ →
    ∃ ψ : G →ₜ* A, Function.Surjective ψ ∧ α.comp ψ = φ

variable {G H : Type u} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    {R : Subgroup (G × H)} {M N : Subgroup H} [M.Normal] [N.Normal]

/-- The natural map from the finer quotient to the coarser quotient. -/
def quotientStep (hle : M ≤ N) : H ⧸ M →ₜ* H ⧸ N :=
  QuotientGroup.mapContinuousMonoidHom (N := M) (M := N) (ContinuousMonoidHom.id H) hle

/-- Evaluation of the transition on representatives. -/
@[simp] theorem quotientStep_mk (hle : M ≤ N) (y : H) :
    quotientStep hle (QuotientGroup.mk' M y) = QuotientGroup.mk' N y :=
  rfl

/-- The transition between nested quotients is surjective. -/
theorem quotientStep_surjective (hle : M ≤ N) :
    Function.Surjective (quotientStep hle) := by
  intro z
  obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective N z
  exact ⟨QuotientGroup.mk' M y, rfl⟩

/-- Given proper lifts along the map from `H/M` onto `H/N`, every
closed subdirect product with right kernel `N` can be refined to one
with right kernel `M`. -/
theorem IsClosedSubdirect.refine_snd [CompactSpace G] [CompactSpace H]
    [T2Space G] [IsTopologicalGroup H] (hR : IsClosedSubdirect R)
    (hn : R.goursatSnd = N) (hle : M ≤ N) (hm : IsClosed (M : Set H))
    (hl : HasProperLifts G (quotientStep hle)) :
    ∃ T ≤ R, IsClosedSubdirect T ∧ T.goursatSnd = M := by
  obtain ⟨φ, hφ, he⟩ := hR.quotient_epimorphism N hn
  obtain ⟨ψ, hψ, hp⟩ := hl φ hφ
  let T := FiberProduct.subgroup ψ.toMonoidHom (QuotientGroup.mk' M)
  refine ⟨T, ?_, isClosedSubdirect_pullback ψ (ContinuousMonoidHom.quotientMk M)
    hψ (QuotientGroup.mk'_surjective M), ?_⟩
  · rintro ⟨g, y⟩ (ht : ψ g = QuotientGroup.mk' M y)
    apply (he g y).mpr
    rw [← hp]
    exact congrArg (quotientStep hle) ht
  · exact (goursatSnd_pullback _ _).trans (QuotientGroup.ker_mk' M)

end ProCGroups.FreeProC.Characterization
