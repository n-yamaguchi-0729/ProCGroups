/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.NormalSubgroups.Accessible.Chains
public import Nyll.ProCGroups.Profinite.FrattiniIntersections

/-!
# Subnormality of images of accessible subgroups

In a finite quotient, a limit term of an accessible chain has the
same image as some earlier term. Transfinite induction therefore
reduces to ordinary subnormality.
-/

@[expose] public section

namespace ProCGroups.NormalSubgroups

open _root_.Subgroup Order Ordinal

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] {H : Subgroup G}

open ProC.OpenNormalSubgroup

variable [IsTopologicalGroup G] [CompactSpace G]

/-- Each term of an accessible chain has subnormal image in every
quotient by an open normal subgroup. -/
theorem AccessibleChain.isSubnormal_image {μ : Ordinal.{u}} (s : AccessibleChain H μ)
    (U : OpenNormalSubgroup G) (i : Ordinal.{u}) (hi : i ≤ μ) :
    ((s.series i).map (quotientProj U).toMonoidHom).IsSubnormal := by
  induction i using Ordinal.limitRecOn with
  | zero =>
    rw [s.start, map_top_of_surjective _ (quotientProj_surjective U)]
    exact IsSubnormal.top
  | add_one i ih =>
    have hle := s.descending le_self_add hi
    have hn := (normal_subgroupOf_iff_le_normalizer hle).mp (s.normal i (succ_le_iff.mp hi))
    exact IsSubnormal.step _ _ (map_mono hle) (ih (le_self_add.trans hi))
      (normal_subgroupOf_of_le_normalizer ((map_mono hn).trans (le_normalizer_map _)))
  | limit i hl ih =>
    let a : Set.Iio i → Subgroup G := fun j ↦ s.series j.val
    have : Nonempty (Set.Iio i) := ⟨⟨0, hl.pos⟩⟩
    have hc (j : Set.Iio i) : IsClosed (a j : Set G) := s.closed j.val (j.property.le.trans hi)
    have hd : Directed (· ≥ ·) a := by
      intro j k
      rcases le_total j.val k.val with h | h
      · exact ⟨k, s.descending h (k.property.le.trans hi), le_rfl⟩
      exact ⟨j, le_rfl, s.descending h (j.property.le.trans hi)⟩
    obtain ⟨j, hj⟩ := exists_map_eq_map_iInf hc hd U
    rw [s.limit i hi hl, ← hj]
    exact ih j.val j.property (j.property.le.trans hi)

/-- **Ribes–Zalesskii, Theorem 8.3.2(a) ⇒ (b).** In each canonical
finite quotient the image of an accessible subgroup is subnormal. -/
theorem IsAccessible.isSubnormal_quotient (h : IsAccessible H) (U : OpenNormalSubgroup G) :
    (H.map (quotientProj U).toMonoidHom).IsSubnormal := by
  obtain ⟨μ, ⟨s⟩⟩ := h
  rw [← s.finish]
  exact s.isSubnormal_image U μ le_rfl

/-- Every continuous epimorphism to a discrete group sends an
accessible subgroup to a subnormal subgroup. -/
theorem IsAccessible.isSubnormal_map (h : IsAccessible H)
    {Q : Type*} [Group Q] [TopologicalSpace Q] [DiscreteTopology Q]
    (f : G →ₜ* Q) (hf : Function.Surjective f) :
    (H.map f.toMonoidHom).IsSubnormal := by
  have ho : IsOpen (f.toMonoidHom.ker : Set G) :=
    (isOpen_discrete ({1} : Set Q)).preimage f.continuous
  let U : OpenNormalSubgroup G := ⟨⟨f.toMonoidHom.ker, ho⟩, inferInstance⟩
  let g := QuotientGroup.lift (U : Subgroup G) f.toMonoidHom (le_refl _)
  have hg : Function.Surjective g := by
    intro y
    obtain ⟨x, rfl⟩ := hf y
    exact ⟨quotientProj U x, rfl⟩
  have hs := (h.isSubnormal_quotient U).map hg
  rw [map_map] at hs
  exact hs

end ProCGroups.NormalSubgroups
