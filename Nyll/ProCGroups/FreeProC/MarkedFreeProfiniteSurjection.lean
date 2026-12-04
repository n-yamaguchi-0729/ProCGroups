/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.MetabelianPeripheralGenerators
public import Nyll.ProCGroups.FreeProC.ProfiniteAbelianCoordinates

/-! # A marked free profinite surjection with fixed abelian coordinates -/

public section

noncomputable section

namespace ProCGroups.FreeProC

open ProCGroups.Abelian ProCGroups.Completion ProCGroups.Generation ProCGroups.ProC
open scoped IsMulCommutative commutatorElement

universe u

variable {P G : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P]
  [T2Space P] [TotallyDisconnectedSpace P]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [TotallyDisconnectedSpace G]

variable {μ : ULift.{u} (Fin 2) → P}

/-- A metabelian profinite group with rank-two free abelianization and a
peripheral normal generator receives a free profinite surjection inducing
an abelian equivalence and taking the basis commutator to a peripheral unit power. -/
theorem exists_markedFreeProfiniteSurjection
    (hμ : IsFreeProCGroup (C := (FiniteGroupClass.allFinite : FiniteGroupClass.{u})) μ)
    (c : TopologicalAbelianization G ≃ₜ*
      (ULift.{u} (Fin 2) → ULift.{u} (Multiplicative ProfiniteInteger)))
    (z : G) [IsMulCommutative (Subgroup.closedCommutator G)]
    (hz : Subgroup.closedCommutator G = (Subgroup.normalClosure ({z} : Set G)).topologicalClosure) :
    ∃ (f : P →ₜ* G) (u : ProfiniteIntegerˣ), Function.Surjective f ∧
      Function.Injective (TopologicalAbelianization.map f) ∧
      f ⁅μ (ULift.up 0), μ (ULift.up 1)⁆ =
        profinitePowerHom z (Multiplicative.ofAdd (u : ProfiniteInteger)) := by
  let D := Subgroup.closedCommutator G
  let p := TopologicalAbelianization.mkₜ G
  obtain ⟨c₀, hc₀⟩ := exists_freeProfiniteAbelianizationCoordinates hμ
  let e := c₀.trans c.symm
  let q := TopologicalAbelianization.mkₜ P
  let w := (ContinuousMonoidHom.toContinuousMonoidHom e).comp q
  have hw : Function.Surjective w := e.surjective.comp (TopologicalAbelianization.surjective_mk P)
  obtain ⟨x, hx⟩ := TopologicalAbelianization.surjective_mk G (w (μ (ULift.up 0)))
  obtain ⟨y, hy⟩ := TopologicalAbelianization.surjective_mk G (w (μ (ULift.up 1)))
  have hx' : p x = w (μ (ULift.up 0)) := hx
  have hy' : p y = w (μ (ULift.up 1)) := hy
  have hgen : TopologicallyGenerates (({x, y} : Set G) ∪ (D : Set G)) := by
    apply (topologicallyGenerates_union_closedNormal_iff_quotient
      (Subgroup.isClosed_closedCommutator G)).mpr
    have h := topologicallyGenerates_image_of_continuousMonoidHom_surjective w hw hμ.generates_range
    have hrange : Set.range μ = {μ (ULift.up 0), μ (ULift.up 1)} := by
      ext r
      constructor
      · rintro ⟨⟨i⟩, rfl⟩
        fin_cases i
        · exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
      · rintro (hr | hr)
        · rw [Set.mem_singleton_iff.mp hr]
          exact ⟨ULift.up 0, rfl⟩
        · rw [Set.mem_singleton_iff.mp hr]
          exact ⟨ULift.up 1, rfl⟩
    rw [hrange, Set.image_insert_eq, Set.image_singleton, ← hx', ← hy'] at h
    change TopologicallyGenerates (p '' ({x, y} : Set G))
    simpa only [Set.image_insert_eq, Set.image_singleton] using h
  obtain ⟨a, b, u, hab, hu⟩ := exists_generatingPair_of_abelianPair_and_peripheral x y z hgen hz
  let v (j : ULift.{u} (Fin 2)) := if j.down = 0 then x * a.val else y * b.val
  let f := hμ.liftHom hasOpenNormalBasisInClass_allFinite v continuous_of_discreteTopology
  have hfx : f (μ (ULift.up 0)) = x * a.val :=
    hμ.liftHom_apply hasOpenNormalBasisInClass_allFinite v continuous_of_discreteTopology
      (ULift.up 0)
  have hfy : f (μ (ULift.up 1)) = y * b.val :=
    hμ.liftHom_apply hasOpenNormalBasisInClass_allFinite v continuous_of_discreteTopology
      (ULift.up 1)
  have hsurj : Function.Surjective f := by
    apply continuousMonoidHom_surjective_of_topologicallyGenerates_subset_range f hab
    intro r hr
    rcases Set.mem_insert_iff.mp hr with rfl | hr
    · exact ⟨_, hfx⟩
    · rw [Set.mem_singleton_iff.mp hr]
      exact ⟨_, hfy⟩
  have he : p.comp f = w := by
    apply continuousMonoidHom_ext_of_topologicallyGenerates hμ.generates_range
    rintro _ ⟨⟨j⟩, rfl⟩
    fin_cases j
    · change p (f (μ (ULift.up 0))) = w (μ (ULift.up 0))
      rw [hfx, map_mul, show p a.val = 1 from
        TopologicalAbelianization.mk_eq_one_iff.mpr a.property, mul_one, hx']
    · change p (f (μ (ULift.up 1))) = w (μ (ULift.up 1))
      rw [hfy, map_mul, show p b.val = 1 from
        TopologicalAbelianization.mk_eq_one_iff.mpr b.property, mul_one, hy']
  have hAb : TopologicalAbelianization.map f = ContinuousMonoidHom.toContinuousMonoidHom e := by
    apply TopologicalAbelianization.hom_ext
    intro r
    rw [TopologicalAbelianization.map_apply_mk]
    exact DFunLike.congr_fun he r
  refine ⟨f, u, hsurj, hAb.symm ▸ e.injective, ?_⟩
  rw [map_commutatorElement f, hfx, hfy, hu]

end ProCGroups.FreeProC
