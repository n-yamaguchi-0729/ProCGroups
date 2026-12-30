/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Completion.OpenCorrespondence

/-!
# Relative quotients in the open subgroup correspondence

An open subgroup maps densely into its closure. The quotient by a
relatively normal open subgroup is unchanged by passing to closures.
-/

@[expose] public section

namespace ProCGroups.Completion

open FiniteGroupClass ProC

universe u

variable {C : FiniteGroupClass.{u}} (hC : C.Formation) {G : Type u} [Group G]

/-- Restrict any homomorphism to a subgroup of its source and the
closure of the image. The restricted map has dense image. -/
theorem denseRange_map_closure {A B : Type*} [Group A] [Group B] [TopologicalSpace B]
    [IsTopologicalGroup B] (f : A →* B) (L : Subgroup A) :
    DenseRange ((f.comp L.subtype).codRestrict (L.map f).topologicalClosure
      (fun x ↦ Subgroup.le_topologicalClosure _ ⟨x.val, x.property, rfl⟩)) := by
  apply Topology.IsInducing.subtypeVal.dense_iff.mpr
  intro x
  refine closure_mono ?_ (show x.val ∈ closure (L.map f : Set B) from x.property)
  rintro _ ⟨a, ha, rfl⟩
  exact ⟨_, ⟨⟨a, ha⟩, rfl⟩, rfl⟩

/-- **Ribes–Zalesskii, Proposition 3.2.2(d).** If the lower subgroup
is open and relatively normal, the upper subgroup need not be open.
The relative quotient is isomorphic to the quotient of the closures. -/
theorem quotient_closure_equiv {K L : Subgroup G} (hk : hC.quotients.IsOpenSubgroup K)
    [(K.subgroupOf L).Normal] :
    let U := (K.map (canonicalHom hC G)).topologicalClosure
    let V := (L.map (canonicalHom hC G)).topologicalClosure
    ∃ _ : (U.subgroupOf V).Normal, Nonempty ((L ⧸ K.subgroupOf L) ≃* V ⧸ U.subgroupOf V) := by
  let ι := canonicalHom hC G
  let U := (K.map ι).topologicalClosure
  let V := (L.map ι).topologicalClosure
  let f : L →* V := (ι.comp L.subtype).codRestrict V
    (fun x ↦ Subgroup.le_topologicalClosure _ ⟨x.val, x.property, rfl⟩)
  have hd : DenseRange f := denseRange_map_closure ι L
  have ho : IsOpen (U.subgroupOf V : Set V) :=
    (isOpen_closure_map hC hk).preimage continuous_subtypeVal
  have he : (U.subgroupOf V).comap f = K.subgroupOf L :=
    congrArg (fun S : Subgroup G ↦ S.subgroupOf L) (comap_closure_map_of_open hC hk)
  have hn : (U.subgroupOf V).Normal :=
    (normal_comap_iff f hd ho).mp (by rw [he]; infer_instance)
  exact ⟨hn, ⟨(QuotientGroup.quotientMulEquivOfEq he.symm).trans (quotientEquiv f hd ho)⟩⟩

end ProCGroups.Completion
