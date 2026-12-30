/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Projective.BundledProjectivity
public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Projective.DirectFactors

/-!
# Enough projectives and the summand criterion

A free profinite module on a set converging to zero maps continuously
onto any given profinite module. Splitting such a surjection characterizes
the projectives (Ribes–Zalesskii, Proposition 5.4.2(b,c)).
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

universe u v w z t

section

variable {R M : Type*} [Ring R] [TopologicalSpace R]
  [AddCommGroup M] [Module R M] [TopologicalSpace M] [CompactSpace R]
variable {N : Type*} [AddCommGroup N] [Module R N] [TopologicalSpace N]

/-- Every summand of a free profinite module is projective, with no
universe restrictions on the free module or its basis. -/
theorem ProfiniteFree.projective_of_factor
    [IsTopologicalAddGroup N] [ContinuousSMul R N] [CompactSpace N]
    [TotallyDisconnectedSpace N] (h : ProfiniteFree.{z, t} R N) (hf : IsModuleFactor R M N) :
    ProfiniteProjective.{w} R M :=
  hf.projective h.projective

end

variable {R : Type u} [Ring R] [TopologicalSpace R] [IsTopologicalRing R] [CompactSpace R]
  [T2Space R] [TotallyDisconnectedSpace R]
variable {M : Type v} [AddCommGroup M] [Module R M] [TopologicalSpace M]
  [IsTopologicalAddGroup M] [ContinuousSMul R M] [CompactSpace M] [T2Space M]
  [TotallyDisconnectedSpace M]

variable (R M)

omit [T2Space R] in
/-- There are enough projectives. The source can be taken to be a free
profinite module on a set indexed by a subset of the target. -/
theorem enough_profiniteProjectives :
    ∃ S : Set M, ProfiniteProjective.{w} R (S → R) ∧
      ∃ p : (S → R) →L[R] M, Function.Surjective p := by
  obtain ⟨S, p, hp, _⟩ := FreeModule.exists_product_surjection R M
  exact ⟨S, profiniteProjective_product R S, p, hp⟩

variable {R M}

/-- Projectivity is equivalent to being a direct summand of a power of
the ring. -/
theorem profiniteProjective_iff_factor_product :
    ProfiniteProjective.{w} R M ↔ ∃ S : Set M, IsModuleFactor R M (S → R) := by
  constructor
  · intro h
    obtain ⟨S, p, hp, _⟩ := FreeModule.exists_product_surjection R M
    exact ⟨S, h.isModuleFactor p hp⟩
  · rintro ⟨S, hs⟩
    exact hs.projective (profiniteProjective_product R S)

/-- The projective profinite modules are precisely the direct summands of
free profinite modules. -/
theorem profiniteProjective_iff_factor_free :
    ProfiniteProjective.{w} R M ↔
    ∃ N : Type (max u v), ∃ _ : AddCommGroup N, ∃ _ : Module R N, ∃ _ : TopologicalSpace N,
      ∃ _ : IsTopologicalAddGroup N, ∃ _ : ContinuousSMul R N, ∃ _ : CompactSpace N,
        ∃ _ : T2Space N, ∃ _ : TotallyDisconnectedSpace N,
          ProfiniteFree.{v, z} R N ∧ IsModuleFactor R M N := by
  constructor
  · intro h
    obtain ⟨S, hs⟩ := profiniteProjective_iff_factor_product.mp h
    exact ⟨S → R, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance, profiniteFree_product R S, hs⟩
  · rintro ⟨N, _, _, _, _, _, _, _, _, hn, hs⟩
    exact hs.projective hn.projective

end CompletedGroupAlgebra
