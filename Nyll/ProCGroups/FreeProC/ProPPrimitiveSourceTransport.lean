/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.ProPPrimitiveBasis
public import Nyll.ProCGroups.ProC.Subgroups.Closed

/-!
# Transporting a prescribed primitive free generator to the original group

A constructed free-source equivalence transports the actual free basis. Naturality of the
closed power-commutator subgroup transports primitivity. The resulting basis is a family in
the original group, with the prescribed original element in its range.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.FreeProC

universe u

/-- A finite free family is transported through a topological group isomorphism. -/
theorem IsEpimorphicallyFreeProCGroupOnConvergingSet.ofContinuousMulEquiv_of_finite
    {C : FiniteGroupClass.{u}} {I : Type u} [Finite I]
    {G H : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace H] [T2Space H] [TotallyDisconnectedSpace H]
    {ι : I → G}
    (hι : IsEpimorphicallyFreeProCGroupOnConvergingSet (C := C) I G ι)
    (e : G ≃ₜ* H) :
    IsEpimorphicallyFreeProCGroupOnConvergingSet (C := C) I H (fun i => e (ι i)) := by
  refine ⟨ProC.HasOpenNormalBasisInClass.ofContinuousMulEquiv
    hι.hasOpenNormalBasisInClass e,
    FamilyConvergesToOneAlongOpenSubgroups.of_finite_domain _, ?_, ?_⟩
  · have h := Generation.topologicallyGenerates_image_of_continuousSurjective
      e.toMulEquiv.toMonoidHom e.continuous e.surjective hι.generates_range
    exact (congrArg (fun s : Set H => Generation.TopologicallyGenerates s)
      (Set.range_comp' (fun x => e x) ι)).mpr h
  · intro K _ _ _ _ _ _ hK φ hφ hgen
    obtain ⟨f, hf, huniq⟩ := hι.existsUnique_lift hK φ hφ hgen
    refine ⟨f.comp e.symm.toMulEquiv.toMonoidHom, ⟨hf.1.comp e.symm.continuous, ?_⟩, ?_⟩
    · intro i
      change f (e.symm (e (ι i))) = φ i
      rw [e.symm_apply_apply]
      exact hf.2 i
    · intro g hg
      have heq : g.comp e.toMulEquiv.toMonoidHom = f :=
        huniq _ ⟨hg.1.comp e.continuous, hg.2⟩
      apply MonoidHom.ext
      intro h
      have hv := DFunLike.congr_fun heq (e.symm h)
      change g (e (e.symm h)) = f (e.symm h) at hv
      rw [e.apply_symm_apply] at hv
      exact hv

/-- A primitive element in a group with a constructed free-source equivalence belongs to
an actual finite free basis of that original group. -/
theorem exists_freeProPBasis_containing_of_equiv_and_not_mem_powerCommutator
    {p : ℕ} [Fact p.Prime]
    (sourceData : EpimorphicallyFreeProCGroupOnConvergingSetData.{u, u}
      (FiniteGroupClass.pGroup p))
    {d : ℕ} (hbasis : Cardinal.mk sourceData.basis = d)
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (e : sourceData.carrier ≃ₜ* G)
    (x : G) (hx : x ∉ ClassFieldTower.ProP.closedPowerCommutator p G) :
    ∃ (I : Type u) (μ : I → G), Cardinal.mk I = d ∧
      IsEpimorphicallyFreeProCGroupOnConvergingSet
        (C := FiniteGroupClass.pGroup p) I G μ ∧ x ∈ Set.range μ := by
  have hx' : e.symm x ∉ ClassFieldTower.ProP.closedPowerCommutator p sourceData.carrier := by
    intro h
    apply hx
    have hmap := ClassFieldTower.ProP.closedPowerCommutator_map_le p sourceData.carrier
      (ContinuousMonoidHom.ofClass e) ⟨e.symm x, h, e.apply_symm_apply x⟩
    exact hmap
  obtain ⟨I, μ, hcard, hfree, i, hi⟩ :=
    ClassFieldTower.ProP.exists_freeProPBasis_containing_of_not_mem_powerCommutator
      sourceData hbasis (e.symm x) hx'
  let eI : I ≃ Fin d := Classical.choice (Cardinal.mk_eq_nat_iff.mp hcard)
  let : Finite I := Finite.of_injective eI eI.injective
  refine ⟨I, fun i => e (μ i), hcard, hfree.ofContinuousMulEquiv_of_finite e, i, ?_⟩
  exact e.toMulEquiv.eq_symm_apply.mp hi

end ProCGroups.FreeProC
