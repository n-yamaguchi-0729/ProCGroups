/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.Pointed.Comparison
public import Nyll.ProCGroups.FreeProC.Pointed.OnePoint

/-!
# Separation of generators of nontrivial free groups

If two letters agree, alter a finite generating map on a clopen
neighborhood of one of them. The other keeps its old value, so none
of the original values are lost. This argument only needs a nontrivial
finite quotient, and works even for formations with no cyclic members
other than the trivial group.
-/

@[expose] public section

namespace ProCGroups.FreeProC

open FiniteGroupClass Generation ProC

universe u

/-- A pointed map to a discrete nontrivial space can separate a chosen
pair after a modification preserving all values in its original range. -/
theorem exists_separating_map {X A : Type*} [TopologicalSpace X] [TotallySeparatedSpace X]
    [TopologicalSpace A] [DiscreteTopology A] [Nontrivial A] (φ : X → A) (hφ : Continuous φ)
    (x₀ : X) {x y : X} (hxy : x ≠ y) (hx : x ≠ x₀) :
    ∃ ψ : X → A, Continuous ψ ∧ ψ x₀ = φ x₀ ∧ Set.range φ ⊆ Set.range ψ ∧ ψ x ≠ ψ y := by
  classical
  by_cases he : φ x = φ y
  · obtain ⟨U, hu, hxu, hyu⟩ := exists_isClopen_of_totally_separated hxy
    obtain ⟨V, hv, hxv, hb⟩ := exists_isClopen_of_totally_separated hx
    let W := U ∩ V ∩ φ ⁻¹' {φ x}
    have hw : IsClopen W := (hu.inter hv).inter ((isClopen_discrete _).preimage hφ)
    have hxw : x ∈ W := ⟨⟨hxu, hxv⟩, rfl⟩
    have hyw : y ∉ W := fun h ↦ hyu h.1.1
    have hbw : x₀ ∉ W := fun h ↦ hb h.1.2
    obtain ⟨a, ha⟩ := exists_ne (φ y)
    let ψ := W.piecewise (fun _ ↦ a) φ
    have hψ : Continuous ψ := by
      apply continuous_piecewise _ continuous_const.continuousOn hφ.continuousOn
      rw [hw.frontier_eq]
      exact fun _ h ↦ False.elim h
    have hψ' {z : X} (hz : z ∉ W) : ψ z = φ z := Set.piecewise_eq_of_notMem _ _ _ hz
    refine ⟨ψ, hψ, hψ' hbw, ?_, ?_⟩
    · rintro _ ⟨z, rfl⟩
      by_cases hz : z ∈ W
      · exact ⟨y, (hψ' hyw).trans (he.symm.trans (Eq.symm hz.2))⟩
      · exact ⟨z, hψ' hz⟩
    · rw [hψ' hyw, show ψ x = a from Set.piecewise_eq_of_mem _ _ _ hxw]
      exact ha
  exact ⟨φ, hφ, rfl, Set.Subset.rfl, he⟩

namespace IsEpimorphicallyPointedFreeProCGroupOn

variable {C : FiniteGroupClass.{u}} {X : Type u} [TopologicalSpace X] [TotallySeparatedSpace X]
    {x₀ : X}
    {F : Type u} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    {ι : X → F} (hι : IsEpimorphicallyPointedFreeProCGroupOn (C := C) X x₀ F ι)

include hι in
/-- **Ribes–Zalesskii, Lemma 3.3.1.** A pointed topological basis
of a nontrivial free pro-\(C\) group is injective. -/
theorem injective (hC : C.Formation) [Nontrivial F] : Function.Injective ι := by
  obtain ⟨a, ha⟩ := exists_ne (1 : F)
  obtain ⟨U, hu⟩ := hι.hasOpenNormalBasisInClass.exists_openNormalSubgroupInClass_not_mem ha
  let q := OpenNormalSubgroup.quotientProj U.val
  have : Nontrivial (F ⧸ U.val.toSubgroup) :=
    ⟨q a, 1, fun h ↦ hu (OpenNormalSubgroup.quotientProj_eq_one_iff.mp h)⟩
  have hs := OpenNormalSubgroup.quotientProj_surjective U.val
  have hQ := HasOpenNormalBasisInClass.of_surjective hC hι.hasOpenNormalBasisInClass q hs
  have hg : TopologicallyGenerates (Set.range (q ∘ ι)) := by
    rw [Set.range_comp]
    exact topologicallyGenerates_image_of_continuousMonoidHom_surjective q hs hι.generates_range
  have hsep {x y : X} (hxy : x ≠ y) (hx : x ≠ x₀) : ι x ≠ ι y := by
    obtain ⟨ψ, hc, hb, hr, hn⟩ := exists_separating_map (q ∘ ι)
      (q.continuous.comp hι.continuous_ι) x₀ hxy hx
    rw [Function.comp_apply, hι.map_base, map_one] at hb
    let f := hι.lift hQ ψ hc hb (topologicallyGenerates_mono hg hr)
    have he (z : X) : f (ι z) = ψ z := hι.lift_apply _ _ _ _ _ z
    exact fun h ↦ hn ((he x).symm.trans ((congrArg f h).trans (he y)))
  intro x y h
  by_contra hxy
  by_cases hx : x = x₀
  · exact hsep (Ne.symm hxy) (fun hy ↦ hxy (hx.trans hy.symm)) h.symm
  · exact hsep hxy hx h

end IsEpimorphicallyPointedFreeProCGroupOn

end ProCGroups.FreeProC
