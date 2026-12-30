/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.Multiplicity.DetectingSolutions
public import Nyll.ProCGroups.FreeProC.Multiplicity.ProjectedProblem

/-!
# Strong lifting from the number of finite solutions
-/

@[expose] public section

namespace ProCGroups.FreeProC.Characterization

open LocalWeight ProC

universe u

open Generation FiniteGeneration
open scoped Cardinal

variable {C : FiniteGroupClass.{u}} {κ : Cardinal.{u}}
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

namespace HasExactFiniteSolutionCount

variable (hC : C.Formation) (h : HasExactFiniteSolutionCount C G κ) (hκ : ℵ₀ ≤ κ)

include hC h hκ

omit [TotallyDisconnectedSpace G] in
/-- A finite minimal normal kernel can be retained in a finite
quotient of the covering group. Solving the projected problem with
a solution that detects the original kernel gives a proper lift. -/
theorem hasProperLifts_of_chief
    {A : Type u} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [CompactSpace A] [T2Space A] [TotallyDisconnectedSpace A]
    {B : Type u} [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    [CompactSpace B] [T2Space B] [TotallyDisconnectedSpace B]
    (α : A →ₜ* B) (hα : Function.Surjective α) (ha : HasOpenNormalBasisInClass C A)
    (hf : Finite α.toMonoidHom.ker) (hs : IsChiefStep α.toMonoidHom.ker ⊥)
    (hb : localWeight B < κ) : HasProperLifts G α := by
  intro φ hφ
  obtain ⟨V, hv⟩ := exists_openNormalSubgroup_inf_eq_bot_of_finite α.toMonoidHom.ker
  let q := ContinuousMonoidHom.quotientMk (V : Subgroup A)
  have hq : Function.Surjective q := QuotientGroup.mk'_surjective _
  have hi : q.toMonoidHom.ker ⊓ α.toMonoidHom.ker = ⊥ := by
    change (QuotientGroup.mk' (V : Subgroup A)).ker ⊓ α.toMonoidHom.ker = ⊥
    rwa [QuotientGroup.ker_mk']
  let L := α.toMonoidHom.ker.map q.toMonoidHom
  have : L.Normal := Subgroup.Normal.map inferInstance q.toMonoidHom hq
  have hl : L ≠ ⊥ := (hs.map_of_inf_ker_eq_bot q.toMonoidHom hi).2.1.ne'
  obtain ⟨γ, hγ, he⟩ := exists_projected_epimorphism α q hα hq (L := L) le_rfl
  obtain ⟨β, hβ, hp, hd⟩ := h.exists_detecting_solution hC hκ φ hφ hb
    (ha.quotient_mem hC V) hl γ hγ
  obtain ⟨ψ, hψ, ht, _⟩ := exists_proper_lift_of_detecting φ α β q hφ hα hβ hs hi rfl γ he hp hd
  exact ⟨ψ, hψ, ht⟩

/-- Having the specified number of proper solutions of every
nontrivial finite problem implies strong lifting. -/
theorem hasStrongLiftingProperty (hw : localWeight G ≤ κ) :
    HasStrongLiftingProperty G (.proC C) := by
  apply HasStrongLiftingProperty.of_chief (EpimorphismClass.admissible_proC hC)
  intro A _ _ _ _ _ _ B _ _ _ _ _ _ α hα he hb _
  exact h.hasProperLifts_of_chief hC hκ α hα he.1.1.1 he.1.2 he.2 (hb.trans_le hw)

end HasExactFiniteSolutionCount

end ProCGroups.FreeProC.Characterization
