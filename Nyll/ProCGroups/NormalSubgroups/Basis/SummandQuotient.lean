/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.NormalSubgroups.Basis.SummandProjection

/-!
# Quotient by the normal closure of a basis summand

The quotient is the pointed free group on the first summand.
This assertion holds for every formation, independently of the
existence of a marked splitting.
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


/-- Collapsing the second summand identifies the quotient by its
normal closure with the free group on the first summand. -/
theorem exists_summandEquiv (hC : C.Formation) :
    let N := closedNormalClosure (range (fun y : Y ↦ ι y))
    ∃ e : G ≃ₜ* (F ⧸ N), ∀ x : X, e (a x) = QuotientGroup.mk' N (ι x) := by
  let N := closedNormalClosure (range (fun y : Y ↦ ι y))
  have hn : IsClosed (N : Set F) := closedNormalClosure_isClosed _
  have : IsClosed (N : Set F) := hn
  have := totallyDisconnectedSpace_quotient_closedNormal N hn
  let q := ContinuousMonoidHom.quotientMk N
  have hq : HasOpenNormalBasisInClass C (F ⧸ N) :=
    HasOpenNormalBasisInClass.of_surjective hC hι.hasOpenNormalBasisInClass q
      (QuotientGroup.mk'_surjective N)
  have hy (y : Y) : q (ι y) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr
      (subset_closedNormalClosure (range (fun a : Y ↦ ι a)) ⟨y, rfl⟩)
  let c (x : X) := q (ι x)
  have hc : Continuous c := q.continuous.comp (hι.continuous_ι.comp continuous_subtypeVal)
  have hb : c ⟨z, h.left⟩ = 1 := hy ⟨z, h.right⟩
  have hg : TopologicallyGenerates (range c) := by
    apply topologicallyGenerates_insert_one_iff.mp
    apply topologicallyGenerates_mono (topologicallyGenerates_quotient_image N hι.generates_range)
    rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
    rcases (show w ∈ X ∪ Y from h.cover.symm ▸ mem_univ _) with hw | hw
    · exact .inr ⟨⟨w, hw⟩, rfl⟩
    · exact .inl (hy ⟨w, hw⟩)
  let t := ha.lift hq c hc hb hg
  have ht (x : X) : t (a x) = c x := ha.lift_apply _ _ _ _ _ x
  obtain ⟨p, hp, hpx, hpy⟩ := exists_summandProjection h hι ha
  have he : t.comp p = q := by
    apply hι.hom_ext
    intro w
    change t (p (ι w)) = _
    rcases (show w ∈ X ∪ Y from h.cover.symm ▸ mem_univ _) with hw | hw
    · exact (congrArg t (hpx ⟨w, hw⟩)).trans (ht ⟨w, hw⟩)
    · exact (congrArg t (hpy ⟨w, hw⟩)).trans ((map_one t).trans (hy ⟨w, hw⟩).symm)
  have hk : N ≤ p.toMonoidHom.ker := by
    apply closedNormalClosure_le_closed_normal (ContinuousMonoidHom.isClosed_ker p)
    rintro _ ⟨y, rfl⟩
    exact hpy y
  have hi : Function.Injective t := by
    apply (injective_iff_map_eq_one t).mpr
    intro x hx
    obtain ⟨w, rfl⟩ := hp x
    have hw : q w = 1 := (DFunLike.congr_fun he w).symm.trans hx
    exact hk ((QuotientGroup.eq_one_iff w).mp hw)
  exact ⟨ContinuousMulEquiv.ofBijectiveCompactToT2 t.toMonoidHom t.continuous
    ⟨hi, ha.lift_surjective _ _ _ _ _⟩, ht⟩

end ProCGroups.NormalSubgroups
