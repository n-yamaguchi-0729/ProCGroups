/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGroups.MelnikovClassification

/-!
# Testing subgroup closure on simple members

The largest subgroup-closed part of an extension-closed class remains
extension closed. Consequently it suffices to check subgroups of the
simple members of a Melnikov formation.
-/

@[expose] public section

namespace ProCGroups.FiniteGroupClass

universe u

/-- Keep the groups all of whose subgroups belong to the given class. -/
def subgroupInterior (C : FiniteGroupClass.{u}) : FiniteGroupClass.{u} where
  pred G _ := ∀ H : Subgroup G, C H
  finite_of_mem h := finite (C.mem_of_mulEquiv Subgroup.topEquiv (h ⊤))
  mem_of_mulEquiv e h K :=
    C.mem_of_mulEquiv (K.equivMapOfInjective e.symm.toMonoidHom e.symm.injective).symm (h _)

variable {C : FiniteGroupClass.{u}}

/-- A group embedding into the subgroup-closed part belongs to the original class. -/
theorem mem_of_injective_of_subgroupInterior {G H : Type u} [Group G] [Group H]
    (hH : subgroupInterior C H) (f : G →* H) (hf : Function.Injective f) : C G :=
  C.mem_of_mulEquiv (MonoidHom.ofInjective hf).symm (hH f.range)

/-- A subgroup of an extension is an extension of a subgroup of the
quotient by a subgroup of the kernel. -/
theorem ExtensionClosed.subgroupInterior (hE : ExtensionClosed C) :
    ExtensionClosed (subgroupInterior C) := by
  intro G _ N _ hN hQ H
  let q := QuotientGroup.mk' N
  let f := q.subgroupMap H
  refine hE.of_ker (q.subgroupMap_surjective H) ?_ (hQ (H.map q))
  have hmem (x : f.ker) : x.val.val ∈ N := by
    apply (QuotientGroup.eq_one_iff _).mp
    exact congrArg Subtype.val (MonoidHom.mem_ker.mp x.property)
  let g := (H.subtype.comp f.ker.subtype).codRestrict N hmem
  apply mem_of_injective_of_subgroupInterior hN g
  exact fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun x : N ↦ x.val) h))

/-- A Melnikov formation is subgroup closed precisely when every subgroup
of every simple member belongs to it. -/
theorem MelnikovFormation.subgroupClosed_iff (hC : MelnikovFormation C) :
    SubgroupClosed C ↔ ∀ (S : Type u) [Group S] [IsSimpleGroup S], C S → subgroupInterior C S := by
  constructor
  · exact fun h _ _ _ hs H ↦ h H hs
  · intro h G _ H hG
    have h₁ : ContainsTrivialQuotients (subgroupInterior C) := by
      constructor
      intro T _ ht K
      exact hC.containsTrivialQuotients.of_subsingleton inferInstance
    have hG' : subgroupInterior C G := ((hC.mem_iff_hasCompositionSeries G).mp hG).mem
      h₁ (ExtensionClosed.subgroupInterior hC.extensionClosed) h
    exact hG' H

end ProCGroups.FiniteGroupClass
