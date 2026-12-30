/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProducts.Malnormality.Factors
public import Nyll.ProCGroups.FreeProducts.Cartesian.Projection
public import Nyll.ProCGroups.FiniteGroups.StandardClasses

/-!
# Failure of malnormality for the abelian variety

Ribes–Zalesskii, Theorem 9.1.12 uses an extension-closed variety in
the proof. For the abelian variety the other factor contributes
elements to the centralizer of every nonidentity element.
-/

@[expose] public section

namespace ProCGroups.FreeProducts

open ProC FiniteGroupClass

universe u

variable {A : Type u} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [CompactSpace A] [T2Space A] [TotallyDisconnectedSpace A]
    {B : Type u} [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    [CompactSpace B] [T2Space B] [TotallyDisconnectedSpace B]
    [Nontrivial A] [Nontrivial B]

/-- For two nontrivial pro-abelian groups the left factor in their
free pro-abelian product fails to be malnormal. -/
theorem not_isMalnormal_inl_abelian (hA : HasOpenNormalBasisInClass abelian A)
    (hB : HasOpenNormalBasisInClass abelian B) :
    ¬ IsMalnormal (inl abelian A B).toMonoidHom.range := by
  let i := inl abelian A B
  let j := inr abelian A B
  have hF := isFreeProCProduct abelian A B abelian_formation
    (Hereditary.of_subgroupClosed_isomClosed abelian_subgroupClosed abelian_isomClosed)
  intro hm
  obtain ⟨a, ha⟩ := exists_ne (1 : A)
  obtain ⟨b, hb⟩ := exists_ne (1 : B)
  have hia : i a ≠ 1 := fun he ↦ ha (hF.injective_left hA (he.trans (map_one i).symm))
  have hc : j b ∈ Subgroup.centralizer ({i a} : Set (FreeProduct abelian A B)) := by
    apply Subgroup.mem_centralizer_iff.mpr
    rintro _ rfl
    apply hF.hasOpenNormalBasisInClass.eq_of_forall_openNormalSubgroupInClass_quotient_eq
    intro U
    rw [map_mul, map_mul]
    exact U.property.2 _ _
  obtain ⟨x, hx⟩ := hm.centralizer_le ⟨a, rfl⟩ hia hc
  have he := (hF.cartesianProjection_left hA hB x).symm.trans
    ((congrArg (hF.cartesianProjection hA hB) hx).trans (hF.cartesianProjection_right hA hB b))
  exact hb (congrArg Prod.snd he.symm)

end ProCGroups.FreeProducts
