/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.Free.FiniteExtension

/-!
# Pushforward between finite free modules

Mappings preserving the prescribed vanishing sets give continuous linear
maps of coordinate modules by summing over their fibers. These maps are
functorial and preserve surjectivity.
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace FreeModule

variable (R : Type*) [Ring R] [TopologicalSpace R] [IsTopologicalRing R]
  {X Y W : Type*} [Finite X]
  (Z : Set X) (T : Set Y) (U : Set W)

/-- The pushforward of coefficients on nonvanishing generators. -/
def pushforward (f : X → Y) : Coordinates R Z →L[R] Coordinates R T :=
  finiteLift R Z (basis R T ∘ f)

/-- A map preserving the vanishing sets induces the expected map on generators. -/
theorem pushforward_basis {f : X → Y} (hf : Set.MapsTo f Z T) (x : X) :
    pushforward R Z T f (basis R Z x) = basis R T (f x) :=
  finiteLift_basis R Z _ (fun _ hx ↦ basis_zero R T (hf hx)) x

/-- Pushforward by the identity is the identity. -/
theorem pushforward_id :
    pushforward R Z Z id = ContinuousLinearMap.id R (Coordinates R Z) :=
  coordinates_ext fun x ↦ pushforward_basis R Z Z (Set.mapsTo_id Z) x

/-- Successive pushforwards compose. -/
theorem pushforward_comp [Finite Y] {f : X → Y} {g : Y → W} (hf : Set.MapsTo f Z T)
    (hg : Set.MapsTo g T U) :
    (pushforward R T U g).comp (pushforward R Z T f) = pushforward R Z U (g ∘ f) := by
  apply coordinates_ext
  intro x
  rw [ContinuousLinearMap.comp_apply, pushforward_basis R Z T hf,
    pushforward_basis R T U hg, pushforward_basis R Z U (hg.comp hf)]
  rfl

/-- If the images of all generators lie in a submodule, the entire pushforward
lands in that submodule. -/
theorem pushforward_mem {f : X → Y} (hf : Set.MapsTo f Z T)
    {P : Submodule R (Coordinates R T)} (h : ∀ x, basis R T (f x) ∈ P)
    (v : Coordinates R Z) : pushforward R Z T f v ∈ P := by
  let Q := P.comap (pushforward R Z T f).toLinearMap
  have he : Submodule.span R (Set.range (basis R Z)) ≤ Q := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x, rfl⟩
    change pushforward R Z T f (basis R Z x) ∈ P
    rw [pushforward_basis R Z T hf]
    exact h x
  rw [span_basis] at he
  exact he Submodule.mem_top

/-- Surjective maps of finite generator spaces induce surjective pushforwards. -/
theorem pushforward_surjective [Finite Y] {f : X → Y} (hf : Set.MapsTo f Z T)
    (hs : Function.Surjective f) : Function.Surjective (pushforward R Z T f) := by
  have he : Submodule.span R (Set.range (basis R T)) ≤
      LinearMap.range (pushforward R Z T f).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨y, rfl⟩
    obtain ⟨x, rfl⟩ := hs y
    exact ⟨basis R Z x, pushforward_basis R Z T hf x⟩
  rw [span_basis] at he
  exact fun _ ↦ he Submodule.mem_top

end FreeModule

end CompletedGroupAlgebra
