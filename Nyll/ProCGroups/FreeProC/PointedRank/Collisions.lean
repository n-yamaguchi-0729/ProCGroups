/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.PointedRank.DiscreteFactor
public import Nyll.ProCGroups.FreeProC.Pointed.Interpolation

/-!
# Collisions of continuous maps into small profinite groups
-/

@[expose] public section

namespace ProCGroups.LocalWeight

open scoped Cardinal

universe u

variable {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TotallyDisconnectedSpace X]

variable {B : Type u} [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    [CompactSpace B] [T2Space B] [TotallyDisconnectedSpace B]

omit [TopologicalSpace X] [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X] in
/-- If a function is injective away from a finite set, only finitely
many points can lie above the images of the exceptional points. -/
theorem finite_preimage_image_of_injOn_compl {Y : Type*} {f : X → Y} {s : Set X}
    (hs : s.Finite) (h : Set.InjOn f sᶜ) : (f ⁻¹' (f '' s)).Finite := by
  let t := f ⁻¹' (f '' s)
  have hi : (f '' (t \ s)).Finite :=
    (hs.image f).subset (by rintro _ ⟨x, hx, rfl⟩; exact hx.1)
  have ht := hi.of_finite_image (h.mono (Set.sdiff_subset_compl _ _))
  exact (hs.union ht).subset fun x hx ↦ by
    by_cases hxs : x ∈ s
    · exact Or.inl hxs
    · exact Or.inr ⟨hx, hxs⟩

/-- A function on a profinite space that is injective outside a finite
set becomes injective after adjoining a finite discrete coordinate. -/
theorem rho_le_of_injOn_compl [Infinite X] {f : X → B} (hf : Continuous f)
    {s : Set X} (hs : s.Finite) (h : Set.InjOn f sᶜ) : rho X ≤ localWeight B := by
  classical
  let t := f ⁻¹' (f '' s)
  have ht : t.Finite := finite_preimage_image_of_injOn_compl hs h
  have : Finite t := ht.to_subtype
  let D := Equiv.Perm (Option t)
  let : TopologicalSpace D := ⊥
  have : DiscreteTopology D := ⟨rfl⟩
  let g : t → D := fun x ↦ Equiv.swap none (some x)
  have hg : Function.Injective g := by
    intro x y he
    have he' := DFunLike.congr_fun he none
    exact Option.some.inj ((Equiv.swap_apply_left none (some x)).symm.trans
      (he'.trans (Equiv.swap_apply_left none (some y))))
  obtain ⟨ψ, hc, _, he⟩ := FreeProC.exists_continuous_finite_range_eqOn
    (Function.extend (Subtype.val : t → X) g 1) ht
  have hψ (x : t) : ψ x = g x :=
    (he x.property).trans (Subtype.val_injective.extend_apply g 1 x)
  apply rho_le_of_injective_prod (hf.prodMk hc)
  intro x y hxy
  have h₁ : f x = f y := congrArg Prod.fst hxy
  have h₂ : ψ x = ψ y := congrArg Prod.snd hxy
  by_cases hx : x ∈ t
  · have hy : y ∈ t := show f y ∈ f '' s from h₁ ▸ (show f x ∈ f '' s from hx)
    exact congrArg Subtype.val (hg ((hψ ⟨x, hx⟩).symm.trans (h₂.trans (hψ ⟨y, hy⟩))))
  · exact h (fun hxs ↦ hx ⟨x, hxs, rfl⟩) (fun hys ↦ hx ⟨y, hys, h₁.symm⟩) h₁

/-- Every finite exceptional set leaves two distinct points with
the same image under a map into a group of smaller local weight. -/
theorem exists_collision [Infinite X] {f : X → B} (hf : Continuous f)
    (hw : localWeight B < rho X) {s : Set X} (hs : s.Finite) :
    ∃ x ∉ s, ∃ y ∉ s, x ≠ y ∧ f x = f y := by
  by_contra h
  exact hw.not_ge (rho_le_of_injOn_compl hf hs fun x hx y hy he ↦
    Classical.byContradiction fun hn ↦ h ⟨x, hx, y, hy, hn, he⟩)

end ProCGroups.LocalWeight
