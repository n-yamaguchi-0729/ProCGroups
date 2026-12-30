/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.InverseSystems.GroupUniversalProperty

/-!
# Uniqueness of topological group limits

The universal property in topological groups recovers the underlying
topological limit. Hence two limiting cones have a unique compatible
topological isomorphism.
-/

@[expose] public section

namespace ProCGroups.InverseSystems.InverseSystem

universe u v w

variable {I : Type u} [Preorder I] {S : InverseSystem.{u, v} (I := I)}
  [∀ i, Group (S.X i)] {G : Type w} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {π : ∀ i, G →ₜ* S.X i}

namespace IsGroupLimit

/-- An endomorphism fixing every projection of a group limit is the
identity. -/
theorem endomorphism_eq_id (hπ : S.IsGroupLimit π)
    (f : G →ₜ* G) (hf : ∀ i x, π i (f x) = π i x) : f = ContinuousMonoidHom.id G := by
  let d : ULift.{max u v} G →ₜ* G := ⟨MulEquiv.ulift.toMonoidHom, continuous_uliftDown⟩
  have hc : S.CompatibleMaps (fun i ↦ (π i).comp d) := by
    intro i j h
    funext x
    exact congrFun (hπ.compatible i j h) x.down
  have he : f.comp d = d := (hπ.universal _ hc).unique
    (fun i x ↦ hf i x.down) (fun _ _ ↦ rfl)
  exact ContinuousMonoidHom.ext fun x ↦ DFunLike.congr_fun he (ULift.up x)

variable [IsGroupSystem S] [∀ i, IsTopologicalGroup (S.X i)]

/-- A topological group limit also has the underlying space universal
property, even for sources that are not groups. -/
theorem isInverseLimit (hπ : S.IsGroupLimit π) : S.IsInverseLimit (fun i ↦ π i) := by
  let u : ULift.{w} S.inverseLimit ≃* S.inverseLimit := MulEquiv.ulift
  let d : ULift.{w} S.inverseLimit →ₜ* S.inverseLimit :=
    ⟨MulEquiv.ulift.toMonoidHom, continuous_uliftDown⟩
  let a : S.inverseLimit →ₜ* ULift.{w} S.inverseLimit :=
    ⟨u.symm.toMonoidHom, continuous_uliftUp⟩
  have hc : S.CompatibleMaps (fun i ↦ (S.groupProjection i).comp d) := by
    intro i j h
    funext x
    exact S.projection_compatible x.down i j h
  obtain ⟨k, hk, _⟩ := hπ.universal _ hc
  let g := k.comp a
  let f := S.groupLift π hπ.compatible
  have hgf : g.comp f = ContinuousMonoidHom.id G :=
    hπ.endomorphism_eq_id _ (fun i x ↦ hk i (a (f x)))
  let e : G ≃ₜ S.inverseLimit :=
    { toFun := f
      invFun := g
      left_inv := fun x ↦ DFunLike.congr_fun hgf x
      right_inv := fun x ↦ S.ext fun i ↦ hk i (a x)
      continuous_toFun := f.continuous_toFun
      continuous_invFun := g.continuous_toFun }
  exact isInverseLimit_of_homeomorph e fun _ _ ↦ rfl

/-- **Ribes–Zalesskii, Proposition 1.1.1(b), groups.** The compatible
topological isomorphism between two group limits is unique. -/
theorem existsUnique_continuousMulEquiv (hπ : S.IsGroupLimit π)
    {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {ρ : ∀ i, H →ₜ* S.X i} (hρ : S.IsGroupLimit ρ) :
    ∃! e : G ≃ₜ* H, ∀ i x, ρ i (e x) = π i x := by
  obtain ⟨e, he, _⟩ := hπ.isInverseLimit.existsUnique_homeomorph hρ.isInverseLimit
  have hm (x y : G) : e (x * y) = e x * e y := by
    apply hρ.isInverseLimit.eq_of_proj_eq
    intro i
    rw [he, map_mul, map_mul, he, he]
  let φ : G ≃ₜ* H := { e with map_mul' := hm }
  refine ⟨φ, he, ?_⟩
  exact fun _ hf ↦ ContinuousMulEquiv.ext fun x ↦ hρ.isInverseLimit.eq_of_proj_eq fun i ↦
    (hf i x).trans (he i x).symm

end IsGroupLimit

end ProCGroups.InverseSystems.InverseSystem
