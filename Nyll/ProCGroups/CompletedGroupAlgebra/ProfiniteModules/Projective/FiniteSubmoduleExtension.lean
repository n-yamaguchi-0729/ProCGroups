/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Projective.FiniteUniverses
public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Projective.MaximalExtension
public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.DiscreteSubmodules

/-!
# Finite submodules in domains of maximal extensions

Test the extension property on the intersection of a finite submodule
with the domain of a partial map. Gluing the extension shows that each
finite submodule lies inside every maximal domain.
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace FiniteExtension

open Module.Baer

universe w

variable {R Q B : Type*} [Ring R] [TopologicalSpace R] [AddCommGroup Q]
  [Module R Q] [TopologicalSpace Q] [AddCommGroup B] [Module R B] [TopologicalSpace B]
  [IsTopologicalAddGroup B] [DiscreteTopology B] [ContinuousSMul R B]

/-- Extend a partial linear map compatibly to an arbitrary finite submodule. -/
theorem exists_compatible (h : FiniteExtension.{w} R Q) (m : B →ₗ.[R] Q)
    (D : Submodule R B) [Finite D] :
    ∃ g : D →ₗ[R] Q, ∀ x : m.domain, ∀ y : D, (x : B) = y → m x = g y := by
  let A := m.domain ⊓ D
  have ha : A ≤ m.domain := inf_le_left
  have hd : A ≤ D := inf_le_right
  have : Finite A := Finite.of_injective _ (Submodule.inclusion_injective hd)
  let i : A →L[R] D := ⟨Submodule.inclusion hd, continuous_of_discreteTopology⟩
  let f : A →L[R] Q :=
    ⟨m.toFun.comp (Submodule.inclusion ha), continuous_of_discreteTopology⟩
  obtain ⟨g, hg⟩ := h.extension i (Submodule.inclusion_injective hd) f
  refine ⟨g.toLinearMap, ?_⟩
  rintro ⟨x, hx⟩ ⟨y, hy⟩ (e : x = y)
  subst y
  exact (DFunLike.congr_fun hg (⟨x, hx, hy⟩ : A)).symm

variable {A : Type*} [AddCommGroup A] [Module R A]
  (i : A →ₗ[R] B) (f : A →ₗ[R] Q) [Fact (Function.Injective i)]

/-- Every maximal domain contains every finite submodule. -/
theorem finite_le_maximal (h : FiniteExtension.{w} R Q) (D : Submodule R B) [Finite D] :
    D ≤ (extensionOfMax i f).domain := by
  obtain ⟨g, hg⟩ := h.exists_compatible (extensionOfMax i f).toLinearPMap D
  exact domain_le_maximal i f ⟨D, g⟩ hg

/-- Over a compact ring the maximal domain is the entire discrete module. -/
theorem domain_eq_top [CompactSpace R] (h : FiniteExtension.{w} R Q) :
    (extensionOfMax i f).domain = ⊤ := by
  apply Submodule.eq_top_iff'.mpr
  intro y
  obtain ⟨D, _, hy⟩ := exists_finite_submodule_containing R (Set.finite_singleton y)
  exact h.finite_le_maximal i f D (hy rfl)

end FiniteExtension

end CompletedGroupAlgebra
