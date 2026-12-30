/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.Dimension.Embedding.LiftCriterion
public import Nyll.GaloisCohomology.Dimension.Embedding.FactorSetCriterion
public import Nyll.ProCGroups.ProC.Quotients.EpimorphismSections

/-!
# Elementary abelian lifting and splitting in dimension one

A continuous lift exists as a map of spaces by the section theorem for
profinite groups. The vanishing of H² corrects it to a homomorphism.
Conversely every normalized factor set gives a profinite extension whose
homomorphic section solves its splitting equation.
-/

@[expose] public section

open ProCGroups ProCGroups.ProC
open scoped IsMulCommutative

namespace ContinuousCohomology

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] {p : ℕ}

open EmbeddingProblem

/-- A group of cohomological p-dimension at most one lifts through
every profinite epimorphism with finite elementary abelian p-kernel.
The prescribed map need not be surjective. -/
theorem exists_lift_of_elementary_kernel (hp : p.Prime) (hd : pDimension G p ≤ 1)
    {E : Type u} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E]
    {B : Type v} [Group B] [TopologicalSpace B] [T2Space B]
    (α : E →ₜ* B) (hα : Function.Surjective α)
    (hk : IsFiniteElementaryAbelian p α.toMonoidHom.ker) (φ : G →ₜ* B) :
    ∃ ψ : G →ₜ* E, α.comp ψ = φ := by
  have := hk.finite
  have := hk.commutative
  obtain ⟨t, ht, hr, _⟩ := exists_continuousSection_of_surjective α hα
  let s := t ∘ φ
  have hs : Continuous s := ht.comp φ.continuous
  have he (g : G) : α (s g) = φ g := hr (φ g)
  have ha := kernelModule_continuous α hα φ s hs he
  have hpow (a : kernelModule α hα φ) : p • a = 0 := by
    let k : Additive α.toMonoidHom.ker := a
    have he' : p • k = 0 :=
      Additive.toMul.injective ((toMul_nsmul p k).trans (hk.pow_eq_one k.toMul))
    exact he'
  exact exists_lift_of_splits α hα φ s hs he
    (factorSet_splits_of_pDimension_le_one hp hd ha hpow _)

/-- Every profinite extension of G with finite elementary abelian
p-kernel has a continuous homomorphic section. -/
def SplitsElementaryExtensions (G : Type u) [Group G] [TopologicalSpace G] (p : ℕ) : Prop :=
  ∀ {E : Type u} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E]
    (α : E →ₜ* G), Function.Surjective α → IsFiniteElementaryAbelian p α.toMonoidHom.ker →
    ∃ ψ : G →ₜ* E, α.comp ψ = ContinuousMonoidHom.id G

variable [T2Space G] [TotallyDisconnectedSpace G]

/-- **Ribes–Zalesskii, Theorem 7.5.1(a) ⇔ (c).** The cohomological
p-dimension of a profinite group is at most one if and only if all
profinite extensions by finite elementary abelian p-groups split. -/
theorem pDimension_le_one_iff_splits_elementary_extensions (hp : p.Prime) :
    pDimension G p ≤ 1 ↔ SplitsElementaryExtensions G p := by
  constructor
  · intro hd E _ _ _ _ _ _ α hα hk
    exact exists_lift_of_elementary_kernel hp hd α hα hk (ContinuousMonoidHom.id G)
  intro hs
  apply (pDimension_le_one_iff_factorSet_splits hp).mpr
  intro A _ _ hA he c hc
  have := FactorSet.Extension.isTopologicalGroup c hc hA
  exact (FactorSet.Extension.splits_iff_section c hc).mpr
    (hs (FactorSet.Extension.projection c hc) (FactorSet.Extension.projection_surjective c hc)
      (FactorSet.Extension.elementary_kernel c hc he))

end ContinuousCohomology
