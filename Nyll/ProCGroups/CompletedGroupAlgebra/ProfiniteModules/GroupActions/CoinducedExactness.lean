/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.GroupActions.CoinducedFunctor
public import Mathlib.Algebra.Exact.Basic

/-!
# Exactness of coinduction from the identity subgroup

Maps from the acting group to discrete groups lift pointwise through
surjections. This gives exactness of the coinduced sequence for discrete
abelian groups, including infinite groups of coefficients.
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace GroupModule

namespace Coinduced

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {A B : Type*} [AddCommGroup A] [AddCommGroup B] [TopologicalSpace A]
  [TopologicalSpace B] [IsTopologicalAddGroup A] [IsTopologicalAddGroup B]

variable (G)

/-- Coinduction preserves a surjection to a discrete group. -/
theorem map_surjective [DiscreteTopology B] {f : A →ₜ+ B} (hf : Function.Surjective f) :
    Function.Surjective (map G f).val := by
  intro b
  let s : C(B, A) := ⟨Function.surjInv hf, continuous_of_discreteTopology⟩
  exact ⟨ofMap (s.comp b.toMap), ext fun x ↦ Function.surjInv_eq hf (b.toMap x)⟩

variable {C : Type*} [AddCommGroup C] [TopologicalSpace C] [IsTopologicalAddGroup C]

/-- Coinduction preserves exactness at a discrete middle term. -/
theorem map_exact [DiscreteTopology B] {f : A →ₜ+ B} {g : B →ₜ+ C}
    (he : Function.Exact f g) :
    Function.Exact (map G f).val (map G g).val := by
  intro b
  constructor
  · intro hb
    let s : C(B, A) := ⟨Function.invFun f, continuous_of_discreteTopology⟩
    refine ⟨ofMap (s.comp b.toMap), ext fun x ↦ ?_⟩
    have h : g (b.toMap x) = 0 := congrArg (fun c ↦ c.toMap x) hb
    exact Function.invFun_eq ((he _).mp h)
  · rintro ⟨a, rfl⟩
    exact ext fun x ↦ he.apply_apply_eq_zero (a.toMap x)

/-- Short exact sequences of discrete groups yield short exact sequences
of coinduced modules. -/
theorem map_shortExact [DiscreteTopology B] [DiscreteTopology C]
    {f : A →ₜ+ B} {g : B →ₜ+ C} (hf : Function.Injective f)
    (he : Function.Exact f g) (hg : Function.Surjective g) :
    Function.Injective (map G f).val ∧ Function.Exact (map G f).val (map G g).val ∧
      Function.Surjective (map G g).val :=
  ⟨map_injective G hf, map_exact G he, map_surjective G hg⟩

end Coinduced

end GroupModule

end CompletedGroupAlgebra
