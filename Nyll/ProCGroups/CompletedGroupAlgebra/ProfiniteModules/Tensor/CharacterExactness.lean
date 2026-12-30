/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.ModuleDualExactness

/-!
# Exactness via models of character groups

An identification of the duals with other additive groups transports
the duality criterion for exactness. This is useful for recognizing
the maps induced on the character groups of completed tensor products.
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace ModuleDual

variable {M N P : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
variable [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]
variable [IsTopologicalAddGroup M] [IsTopologicalAddGroup N] [IsTopologicalAddGroup P]

/-- Pullback of additive characters, independently of any further
coefficient ring. -/
def pullHom (f : M →ₜ+ N) : ModuleDual N →+ ModuleDual M :=
  (map (show M →L[ℤ] N from
    ⟨f.toAddMonoidHom.toIntLinearMap, f.continuous⟩)).toLinearMap.toAddMonoidHom

/-- Evaluation of the pullback. -/
theorem pullHom_eval (f : M →ₜ+ N) (χ : ModuleDual N) (x : M) :
    (pullHom f χ).eval x = χ.eval (f x) := rfl

variable {U V W : Type*} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
variable (e : U ≃+ ModuleDual M) (d : V ≃+ ModuleDual N) (c : W ≃+ ModuleDual P)
variable [CompactSpace M] [CompactSpace N] [T2Space N] [TotallyDisconnectedSpace N]

/-- A surjection on the chosen models of the dual groups implies
injectivity of the original homomorphism. -/
theorem injective_of_surjective_model [T2Space M] [TotallyDisconnectedSpace M]
    (f : M →ₜ+ N) (p : V →+ U) (hf : ∀ v, pullHom f (d v) = e (p v))
    (hp : Function.Surjective p) : Function.Injective f := by
  let i : M →L[ℤ] N := ⟨f.toAddMonoidHom.toIntLinearMap, f.continuous⟩
  apply (profinite_map_surjective_iff i).mp
  intro χ
  obtain ⟨u, rfl⟩ := e.surjective χ
  obtain ⟨v, rfl⟩ := hp u
  exact ⟨d v, hf v⟩

/-- Exactness of the reversed sequence of character models is equivalent
to exactness of the original sequence. -/
theorem exact_iff_model [CompactSpace P] [T2Space P] [TotallyDisconnectedSpace P]
    (f : M →ₜ+ N) (g : N →ₜ+ P) (p : V →+ U) (q : W →+ V)
    (hf : ∀ v, pullHom f (d v) = e (p v)) (hg : ∀ w, pullHom g (c w) = d (q w)) :
    Function.Exact q p ↔ Function.Exact f g := by
  let i : M →L[ℤ] N := ⟨f.toAddMonoidHom.toIntLinearMap, f.continuous⟩
  let j : N →L[ℤ] P := ⟨g.toAddMonoidHom.toIntLinearMap, g.continuous⟩
  exact (AddMonoidHom.exact_iff_of_surjective_of_bijective_of_injective q p
    (pullHom g) (pullHom f) c.toAddMonoidHom d.toAddMonoidHom e.toAddMonoidHom
    (AddMonoidHom.ext hg) (AddMonoidHom.ext hf) c.surjective d.bijective e.injective).trans
    (profinite_exact_iff i j)

end ModuleDual

end CompletedGroupAlgebra
