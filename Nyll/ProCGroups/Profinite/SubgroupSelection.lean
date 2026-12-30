/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.ProC.OpenNormalSubgroups.Separation
public import Nyll.ProCGroups.InverseSystems.CompatibilityAndSurjectivity
public import Nyll.ProCGroups.Profinite.CompatibleSubgroupImages

/-!
# Selecting closed subgroups from finite quotients

A condition on subgroups in the finite quotients, stable under passage to
coarser quotients, is simultaneously realizable as soon as it is realizable
in each quotient. The solution realizes the exact specified images. The
maps between the finite sets of solutions need not be surjective.
-/

@[expose] public section

namespace ProCGroups

open ProC ProC.OpenNormalSubgroup InverseSystems OrderDual

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G]

/-- Choose a closed subgroup whose image satisfies a compatible family
of constraints, using compactness twice (choices and then fibers). -/
theorem exists_closed_subgroup_of_finite_images
    (P : ∀ U : OpenNormalSubgroup G, Subgroup (G ⧸ (U : Subgroup G)) → Prop)
    (hne : ∀ U, ∃ H, P U H)
    (hmap : ∀ {U V : OpenNormalSubgroup G} (h : U ≤ V) {H}, P U H →
      P V (H.map (transition (U := U) (V := V) h).toMonoidHom)) :
    ∃ H : Subgroup G, IsClosed (H : Set G) ∧ ∀ U, P U (H.map (quotientProj U).toMonoidHom) := by
  classical
  let X (i : (OpenNormalSubgroup G)ᵒᵈ) := {H // P (ofDual i) H}
  let t (i : (OpenNormalSubgroup G)ᵒᵈ) : TopologicalSpace (X i) := ⊥
  have d (i : (OpenNormalSubgroup G)ᵒᵈ) : DiscreteTopology (X i) := ⟨rfl⟩
  let f {i j : (OpenNormalSubgroup G)ᵒᵈ} (h : i ≤ j) : X j → X i :=
    fun H ↦ ⟨_, hmap (U := ofDual j) (V := ofDual i) h H.property⟩
  let S : InverseSystem (I := (OpenNormalSubgroup G)ᵒᵈ) := {
    X := X
    topologicalSpace := fun _ ↦ inferInstance
    map := f
    continuous_map := fun _ ↦ continuous_of_discreteTopology
    map_id := by
      intro i
      funext H
      apply Subtype.ext
      have he : (transition (U := ofDual i) (V := ofDual i) le_rfl).toMonoidHom =
          MonoidHom.id _ := by
        apply MonoidHom.ext
        intro x
        obtain ⟨g, rfl⟩ := quotientProj_surjective (ofDual i) x
        rfl
      exact (congrArg H.val.map he).trans (Subgroup.map_id _)
    map_comp := by
      intro i j k hij hjk
      funext H
      apply Subtype.ext
      have he : ((transition (U := ofDual j) (V := ofDual i) hij).toMonoidHom).comp
          (transition (U := ofDual k) (V := ofDual j) hjk).toMonoidHom =
          (transition (U := ofDual k) (V := ofDual i) (hij.trans hjk)).toMonoidHom := by
        apply MonoidHom.ext
        intro x
        obtain ⟨g, rfl⟩ := quotientProj_surjective (ofDual k) x
        rfl
      exact (Subgroup.map_map _ _ _).trans (congrArg H.val.map he) }
  have hfin (i : (OpenNormalSubgroup G)ᵒᵈ) : Finite (S.X i) := by
    let Q := G ⧸ ((ofDual i : OpenNormalSubgroup G) : Subgroup G)
    have : Finite (Subgroup Q) :=
      Finite.of_injective (fun H : Subgroup Q ↦ (H : Set Q)) SetLike.coe_injective
    exact inferInstanceAs (Finite {H // P (ofDual i) H})
  have hn (i : (OpenNormalSubgroup G)ᵒᵈ) : Nonempty (S.X i) := by
    obtain ⟨H, hH⟩ := hne (ofDual i)
    exact ⟨⟨H, hH⟩⟩
  have hd (i : (OpenNormalSubgroup G)ᵒᵈ) : DiscreteTopology (S.X i) := ⟨rfl⟩
  obtain ⟨x⟩ := S.nonempty_inverseLimit_of_finite
    (fun i j ↦ ⟨i ⊔ j, le_sup_left, le_sup_right⟩)
  let p (i : (OpenNormalSubgroup G)ᵒᵈ) := (quotientProj (ofDual i)).toMonoidHom
  let W (i : (OpenNormalSubgroup G)ᵒᵈ) := (show X i from x.val i).val
  refine ⟨⨅ i, (W i).comap (p i), ?_, fun U ↦ ?_⟩
  · rw [Subgroup.coe_iInf]
    refine isClosed_iInter fun i ↦ ?_
    exact (isClosed_discrete (W i).carrier).preimage (quotientProj (ofDual i)).continuous
  · have he := Subgroup.map_iInf_comap_of_compact_surjective p
      (fun i ↦ (quotientProj (ofDual i)).continuous) (fun i ↦ quotientProj_surjective (ofDual i))
      (fun i j h ↦ (transition (U := ofDual j) (V := ofDual i) h).toMonoidHom)
      (fun _ _ _ _ ↦ rfl) W (fun _ ↦ isClosed_discrete _)
      (fun i j h ↦ congrArg (fun y : X i ↦ y.val) (x.property i j h)) (toDual U)
    exact he.symm ▸ (show P U (W (toDual U)) from
      (show X (toDual U) from x.val (toDual U)).property)

end ProCGroups
