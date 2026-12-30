/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.GroupActions.CoinductionAdjunction

/-!
# Functoriality of coinduced continuous functions

An additive homomorphism acts on the values of each function. These
maps are continuous, equivariant and additive in the homomorphism.
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace GroupModule

namespace Coinduced

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {A B : Type*} [AddCommGroup A] [AddCommGroup B] [TopologicalSpace A]
  [TopologicalSpace B] [IsTopologicalAddGroup A] [IsTopologicalAddGroup B]

variable (G) in
/-- Apply a continuous homomorphism pointwise on the coinduced modules. -/
def map (f : A →ₜ+ B) : Hom G (Coinduced G A) (Coinduced G B) := by
  let F : C(A, B) := ⟨f, f.continuous⟩
  let g : Coinduced G A →ₜ+ Coinduced G B := {
    toFun a := ofMap (F.comp a.toMap)
    map_zero' := ext fun _ ↦ map_zero f
    map_add' _ _ := ext fun _ ↦ map_add f _ _
    continuous_toFun := ContinuousMap.continuous_postcomp F }
  exact ⟨g, fun _ _ ↦ ext fun _ ↦ rfl⟩

/-- Evaluate the action on functions. -/
theorem map_apply (f : A →ₜ+ B) (a : Coinduced G A) (x : G) :
    ((map G f).val a).toMap x = f (a.toMap x) := rfl

variable (G)

/-- Pointwise action respects composition. -/
theorem map_comp {C : Type*} [AddCommGroup C] [TopologicalSpace C] [IsTopologicalAddGroup C]
    (g : B →ₜ+ C) (f : A →ₜ+ B) :
    map G (g.comp f) = (map G g).comp (map G f) :=
  Hom.ext fun _ ↦ ext fun _ ↦ rfl

variable (A) in
/-- Pointwise action respects the identity. -/
theorem map_id : map G (ContinuousAddMonoidHom.id A) = identity G (Coinduced G A) :=
  Hom.ext fun _ ↦ ext fun _ ↦ rfl

/-- Addition is pointwise in the homomorphism. -/
theorem map_add_hom (f g : A →ₜ+ B) : map G (f + g) = map G f + map G g :=
  Hom.ext fun _ ↦ ext fun _ ↦ rfl

/-- Coinduction preserves injectivity on underlying functions. -/
theorem map_injective {f : A →ₜ+ B} (hf : Function.Injective f) :
    Function.Injective (map G f).val :=
  fun _ _ he ↦ ext fun x ↦ hf (congrArg (fun a ↦ a.toMap x) he)

end Coinduced

end GroupModule

end CompletedGroupAlgebra
