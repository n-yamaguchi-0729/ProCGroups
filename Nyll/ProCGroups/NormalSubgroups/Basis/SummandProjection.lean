/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.NormalSubgroups.Basis.NormalClosureFree
public import Nyll.ProCGroups.FreeProC.Residual.AbstractFreeness
public import Mathlib.SetTheory.Cardinal.Free

/-!
# The summand projection and marked inclusions

Collapsing the second summand gives a projection to the first free
group for any formation. A section carrying the marked generators
exists precisely when the first family generates a pro-`C` subgroup.
-/

@[expose] public section

namespace ProCGroups.NormalSubgroups

open FiniteGroupClass FreeProC ProC Generation Presentations Set

universe u

variable {Z : Type u} [TopologicalSpace Z] {X Y : Set Z} {z : Z}
  {C : FiniteGroupClass.{u}} {F G : Type u} [Group F] [TopologicalSpace F]
  [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [TotallyDisconnectedSpace G] {ι : Z → F} {a : X → G}
  (h : IsPointedCoproduct X Y z)
  (hι : IsEpimorphicallyPointedFreeProCGroupOn (C := C) Z z F ι)
  (ha : IsEpimorphicallyPointedFreeProCGroupOn (C := C) X ⟨z, h.left⟩ G a)

include hι ha

/-- The projection onto the free group on the first piece. -/
theorem exists_summandProjection :
    ∃ p : F →ₜ* G, Function.Surjective p ∧ (∀ x : X, p (ι x) = a x) ∧
      ∀ y : Y, p (ι y) = 1 := by
  obtain ⟨φ, hc, hx, hy⟩ := h.exists_glue a (fun _ ↦ (1 : G))
    ha.continuous_ι continuous_const ha.map_base
  have hg := topologicallyGenerates_mono ha.generates_range
    (show range a ⊆ range φ by
      rintro _ ⟨x, rfl⟩
      exact ⟨x.val, hx x⟩)
  have hb : φ z = 1 := hy ⟨z, h.right⟩
  let p := hι.lift ha.hasOpenNormalBasisInClass φ hc hb hg
  have he (w : Z) : p (ι w) = φ w := hι.lift_apply _ _ _ _ _ w
  exact ⟨p, hι.lift_surjective _ _ _ _ _, fun x ↦ (he x).trans (hx x),
    fun y ↦ (he y).trans (hy y)⟩

/-- Criterion for the homomorphism which sends every letter of the
first summand to the identically named letter in the full group. -/
theorem exists_marked_inclusion_iff (hC : C.Formation) :
    (∃ s : G →ₜ* F, ∀ x : X, s (a x) = ι x) ↔
      HasOpenNormalBasisInClass C
        (closedSubgroupGenerated (range (fun x : X ↦ ι x)) : Subgroup F) := by
  rw [← ha.existsUnique_lift_iff hC (fun x : X ↦ ι x)
    (hι.continuous_ι.comp continuous_subtypeVal) hι.map_base]
  exact ⟨fun ⟨s, hs⟩ ↦ ⟨s, hs, fun _ ht ↦ ha.hom_ext fun x ↦ (ht x).trans (hs x).symm⟩,
    ExistsUnique.exists⟩

/-- Any marked inclusion splits the summand projection. -/
theorem marked_inclusion_injective {s : G →ₜ* F} (hs : ∀ x : X, s (a x) = ι x) :
    Function.Injective s := by
  obtain ⟨p, _, hp, _⟩ := exists_summandProjection h hι ha
  have he : p.comp s = ContinuousMonoidHom.id G := by
    apply ha.hom_ext
    intro x
    exact (congrArg p (hs x)).trans (hp x)
  exact Function.LeftInverse.injective (g := p) (fun x ↦ DFunLike.congr_fun he x)

omit hι ha in
/-- A nontrivial pointed basis gives an infinite group as soon
as there is a non-basepoint letter and the formation is extension closed. -/
theorem infinite_of_pointed_basis [T1Space Z] [ZeroDimensionalSpace Z] [Nontrivial F]
    (hC : C.MelnikovFormation)
    (hι : IsEpimorphicallyPointedFreeProCGroupOn (C := C) Z z F ι)
    {w : Z} (hw : w ≠ z) : Infinite F := by
  have : Nonempty {x : Z // x ≠ z} := ⟨⟨w, hw⟩⟩
  exact Infinite.of_injective _ (hι.injective_lift_of_extensionClosed hC.formation
    hC.extensionClosed)

end ProCGroups.NormalSubgroups
