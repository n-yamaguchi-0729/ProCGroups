/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.Dimension.DetectPrimitive

/-!
# Finite support of a cochain primitive

If a coefficient map kills a positive-degree class, a finite set of
values witnesses this. The class already vanishes in any intermediate
coefficient submodule containing the image and those values.
-/

@[expose] public section

noncomputable section
universe u
open CategoryTheory TopRep AddCommGroup

namespace ContinuousCohomology

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

open ContRepresentation

variable {A B D : TopRep.{u} ℤ G}

private theorem cocycles_change_comp (g : A ⟶ D) (j : D ⟶ B)
    (n : ℕ) (z : cocycles.{0, u, u} A n) :
    cocyclesMap.{0, u, u} (X := D) (ContinuousMonoidHom.id G) j n
        (cocyclesMap.{0, u, u} (X := A) (ContinuousMonoidHom.id G) g n z) =
      cocyclesMap.{0, u, u} (X := A) (ContinuousMonoidHom.id G) (g ≫ j) n z :=
  (ConcreteCategory.congr_hom (cocyclesMap_comp.{0, u, u} (X := A) (Y := D) (Z := B)
    (ContinuousMonoidHom.id G) (ContinuousMonoidHom.id G) g j n) z).symm

/-- A boundary already admits a primitive in any coefficient submodule
containing a suitable finite set, after mapping the primitive back. -/
theorem exists_finite_support_of_boundary [CompactSpace G] [DiscreteTopology B]
    (n : ℕ) (w : cocycles.{0, u, u} B (n + 1)) (hw : π B (n + 1) w = 0) :
    ∃ s : Set B, s.Finite ∧ ∀ (D : TopRep.{u} ℤ G) (j : D ⟶ B),
      Continuous (fun t : G × D ↦ D.ρ t.1 t.2) → (∀ b ∈ s, ∃ d, j d = b) →
      ∃ a : (homogeneousCochains D).X n,
        (homogeneousCochains B).d n (n + 1)
          ((cochainsMap.{0, u, u} (X := D) (ContinuousMonoidHom.id G) j).f n a) =
        (homogeneousCochains B).iCycles (n + 1) w := by
  obtain ⟨b, hb⟩ := exists_boundary_of_π_eq_zero B n w hw
  let t := resolutionTupleHomeomorph G B (n + 1) b.val
  have ht : (Set.range t).Finite :=
    (isCompact_range t.continuous).finite (isDiscrete_iff_discreteTopology.mpr inferInstance)
  refine ⟨Set.range t, ht, ?_⟩
  intro D j hD h
  obtain ⟨a, ha⟩ := homogeneousCochains_map_preimage_of_tuple_preimages G D B j hD n b
    (fun v ↦ h (t v) ⟨v, rfl⟩)
  exact ⟨a, (congrArg (fun y : (homogeneousCochains B).X n ↦
    (homogeneousCochains B).d n (n + 1) y) ha).trans hb⟩

private theorem exists_finite_support_of_cocycle [CompactSpace G] [DiscreteTopology B]
    (n : ℕ) (w : cocycles.{0, u, u} B (n + 1)) (hw : π B (n + 1) w = 0) :
    ∃ s : Set B, s.Finite ∧ ∀ (D : TopRep.{u} ℤ G) (j : D ⟶ B),
      Function.Injective j → Continuous (fun t : G × D ↦ D.ρ t.1 t.2) →
      (∀ b ∈ s, ∃ d, j d = b) → ∀ z : cocycles.{0, u, u} D (n + 1),
      cocyclesMap.{0, u, u} (X := D) (ContinuousMonoidHom.id G) j _ z = w →
      π D (n + 1) z = 0 := by
  obtain ⟨s, hs, ht⟩ := exists_finite_support_of_boundary n w hw
  refine ⟨s, hs, ?_⟩
  intro D j hj hD h z he
  obtain ⟨a, ha⟩ := ht D j hD h
  exact π_eq_zero_of_mapped_boundary j hj n z a
    (ha.trans (congrArg ((homogeneousCochains B).iCycles (n + 1)) he.symm))

private theorem change_of_representative (f : A ⟶ B) (n : ℕ)
    (x : continuousCohomology.{0, u, u} n A) (z : cocycles.{0, u, u} A n)
    (hz : π A n z = x) :
    map.{0, u, u} (X := A) (ContinuousMonoidHom.id G) f n x =
      π B n (cocyclesMap.{0, u, u} (X := A) (ContinuousMonoidHom.id G) f n z) := by
  subst x
  exact ConcreteCategory.congr_hom (π_map.{0, u, u} (X := A) (Y := B)
    (ContinuousMonoidHom.id G) f n) z

/-- Any vanishing after coefficient change has a finite set of witnessing values. -/
theorem exists_finite_support_of_map_eq_zero [CompactSpace G] [DiscreteTopology B]
    (f : A ⟶ B) (n : ℕ) (x : continuousCohomology (n + 1) A)
    (hx : map (ContinuousMonoidHom.id G) f (n + 1) x = 0) :
    ∃ s : Set B, s.Finite ∧ ∀ (D : TopRep.{u} ℤ G) (j : D ⟶ B),
      Function.Injective j → Continuous (fun t : G × D ↦ D.ρ t.1 t.2) →
      (∀ b ∈ s, ∃ d, j d = b) → ∀ g : A ⟶ D, g ≫ j = f →
      map (ContinuousMonoidHom.id G) g (n + 1) x = 0 := by
  obtain ⟨z, hz⟩ := π_surjective A (n + 1) x
  have hw := (change_of_representative f _ x z hz).symm.trans hx
  obtain ⟨s, hs, ht⟩ := exists_finite_support_of_cocycle n _ hw
  refine ⟨s, hs, ?_⟩
  intro D j hj hD h g hg
  subst f
  exact (change_of_representative g _ x z hz).trans
    (ht D j hj hD h _ (cocycles_change_comp g j _ z))

end ContinuousCohomology
