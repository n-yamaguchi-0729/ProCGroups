/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Module.Injective

/-!
# Gluing into a maximal partial extension

A partial linear extension maximal under enlargement must already contain
the domain of every compatible partial map. This is the algebraic step of
the finite extension criterion for discrete modules.
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace FiniteExtension

open Module.Baer

variable {R Q A B : Type*} [Ring R] [AddCommGroup Q] [Module R Q]
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  (i : A →ₗ[R] B) (f : A →ₗ[R] Q) [Fact (Function.Injective i)]

/-- A compatible partial map cannot enlarge a maximal extension. -/
theorem domain_le_maximal (g : B →ₗ.[R] Q)
    (hg : ∀ x : (extensionOfMax i f).domain, ∀ y : g.domain,
      (x : B) = y → (extensionOfMax i f).toLinearPMap x = g y) :
    g.domain ≤ (extensionOfMax i f).domain := by
  let m := extensionOfMax i f
  let p := m.toLinearPMap.sup g hg
  have hp : m.toLinearPMap ≤ p := m.toLinearPMap.left_le_sup g hg
  let e : ExtensionOf i f := {
    toLinearPMap := p
    le := m.le.trans hp.1
    is_extension := fun a ↦ (m.is_extension a).trans (hp.2 rfl) }
  have he : e = extensionOfMax i f := extensionOfMax_is_max i f e hp
  rw [← he]
  exact (m.toLinearPMap.right_le_sup g hg).1

/-- A maximal extension defined on the whole ambient module yields a
total linear extension. -/
theorem exists_extension_of_domain_eq_top (h : (extensionOfMax i f).domain = ⊤) :
    ∃ g : B →ₗ[R] Q, g.comp i = f := by
  let m := extensionOfMax i f
  have hm (x : B) : x ∈ m.domain := by
    change x ∈ (extensionOfMax i f).domain
    rw [h]
    exact Submodule.mem_top
  let u : B →ₗ[R] m.domain := LinearMap.id.codRestrict _ hm
  exact ⟨m.toFun.comp u, LinearMap.ext fun a ↦ (m.is_extension a).symm⟩

end FiniteExtension

end CompletedGroupAlgebra
