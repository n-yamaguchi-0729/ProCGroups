/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Order.OrderLimits
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.FieldTheory.Galois.Profinite

/-!
# Orders of Galois groups of directed composita

Compute the order in a single ambient Galois group. The subgroup fixing
the compositum is the intersection of the fixing subgroups.
-/

@[expose] public section

namespace ProCGroups

open IntermediateField InfiniteGalois

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] [IsGalois k Ω]

/-- The index of the subgroup fixing a normal subextension is the order
of the Galois group of that subextension, with no finiteness assumption. -/
theorem supernaturalIndex_fixingSubgroup (L : IntermediateField k Ω) [Normal k L] :
    supernaturalIndex L.fixingSubgroup = supernaturalOrder Gal(L/k) := by
  have : IsGalois k L := IsGalois.mk
  let f : Gal(Ω/k) →ₜ* Gal(L/k) :=
    ⟨AlgEquiv.restrictNormalHom L, restrictNormalHom_continuous L⟩
  rw [← L.restrictNormalHom_ker]
  exact supernaturalIndex_ker f (AlgEquiv.restrictNormalHom_surjective Ω)

/-- The Galois group of a directed compositum of normal subextensions has
order the least common multiple of their individual orders. -/
theorem supernaturalOrder_galois_iSup {ι : Type*} [Nonempty ι]
    (F : ι → IntermediateField k Ω) [∀ i, Normal k (F i)] (hd : Directed (· ≤ ·) F) :
    supernaturalOrder Gal((⨆ i, F i : IntermediateField k Ω)/k) =
      ⨆ i, supernaturalOrder Gal(F i/k) := by
  have he : (⨆ i, F i).fixingSubgroup = ⨅ i, (F i).fixingSubgroup := by
    apply le_antisymm (le_iInf fun i ↦ fixingSubgroup_le (le_iSup F i))
    exact (le_fixedField_iff_le_fixingSubgroup _ _).mp
      (iSup_le fun i ↦ (le_fixedField_iff_le_fixingSubgroup _ _).mpr
        (iInf_le (fun j ↦ (F j).fixingSubgroup) i))
  have hdir : Directed (· ≥ ·) (fun i ↦ (F i).fixingSubgroup) := by
    intro i j
    obtain ⟨r, hi, hj⟩ := hd i j
    exact ⟨r, fixingSubgroup_le hi, fixingSubgroup_le hj⟩
  rw [← supernaturalIndex_fixingSubgroup, he,
    supernaturalIndex_iInf (fun i ↦ fixingSubgroup_isClosed (F i)) hdir]
  exact iSup_congr fun i ↦ supernaturalIndex_fixingSubgroup (F i)

/-- In a directed union of finite Galois extensions the supernatural
order is just the lcm of the degrees. -/
theorem supernaturalOrder_galois_iSup_finite {ι : Type*} [Nonempty ι]
    (F : ι → IntermediateField k Ω) [∀ i, IsGalois k (F i)]
    [∀ i, FiniteDimensional k (F i)] (hd : Directed (· ≤ ·) F) :
    supernaturalOrder Gal((⨆ i, F i : IntermediateField k Ω)/k) =
      ⨆ i, Supernatural.ofNat (Module.finrank k (F i)) := by
  rw [supernaturalOrder_galois_iSup F hd]
  refine iSup_congr fun i ↦ ?_
  rw [supernaturalOrder_of_discrete, IsGalois.card_aut_eq_finrank]

end ProCGroups
