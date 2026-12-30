/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.ProC.Quotients.EquivariantHomeomorph
public import Nyll.GaloisCohomology.ClosedShapiro.SubgroupCoinduction

/-!
# Coinduced functions in transversal coordinates

Restriction to a right transversal identifies the underlying
topological group of the coinduced module with the continuous
functions on the orbit space. The coefficient action is assumed
jointly continuous (Ribes–Zalesskii, §6.10).
-/

@[expose] public section

open CategoryTheory ContRepresentation
open ProCGroups.ContinuousMonoidHom (subtype)

noncomputable section

namespace TopRep

universe u

attribute [local instance] TopRep.integralModuleOfRepresentation

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
variable (H : Subgroup G) (hH : IsClosed (H : Set G)) (A : TopRep.{u} ℤ H)

open ProCGroups.ProC.ClosedCosets

variable (hA : Continuous (fun t : H × A ↦ A.ρ t.1 t.2))

/-- Equivariant extension from transversal coordinates. -/
def subgroupCoinducedExtend (v : C(G ⧸ H, A)) : subgroupCoinduced H A := by
  let f : C(G, A) := ⟨fun g ↦ A.ρ (retract H hH g) (v (orbit H g)),
    hA.comp ((continuous_retract H hH).prodMk (v.continuous.comp (continuous_orbit H)))⟩
  refine ⟨f, fun h g ↦ ?_⟩
  change A.ρ (retract H hH (h.val * g)) (v (orbit H (h.val * g))) =
    A.ρ h (A.ρ (retract H hH g) (v (orbit H g)))
  rw [retract_mul, orbit_mul, map_mul]
  rfl

/-- Continuity of the extension operator in the compact-open topology. -/
theorem continuous_subgroupCoinducedExtend :
    Continuous (subgroupCoinducedExtend H hH A hA) := by
  apply continuous_induced_rng.mpr
  change Continuous (fun v : C(G ⧸ H, A) ↦ (subgroupCoinducedExtend H hH A hA v).val)
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact hA.comp (((continuous_retract H hH).comp continuous_snd).prodMk
    (continuous_eval.comp (continuous_fst.prodMk ((continuous_orbit H).comp continuous_snd))))

/-- Continuous coinduction in coset coordinates, including infinite index. -/
def subgroupCoinducedCoordinates : subgroupCoinduced H A ≃ₜ+ C(G ⧸ H, A) where
  toFun v := v.val.comp ⟨fun x ↦ (representative H hH x)⁻¹, (continuous_representative H hH).inv⟩
  invFun := subgroupCoinducedExtend H hH A hA
  map_add' _ _ := rfl
  left_inv v := by
    apply subgroupCoinduced_ext
    intro g
    change A.ρ (retract H hH g) (v.val (representative H hH (orbit H g))⁻¹) = v.val g
    have he := v.property (retract H hH g) (representative H hH (orbit H g))⁻¹
    exact he.symm.trans (congrArg v.val (mul_inv_cancel_right g _))
  right_inv v := by
    apply ContinuousMap.ext
    intro x
    change A.ρ (retract H hH (representative H hH x)⁻¹)
      (v (orbit H (representative H hH x)⁻¹)) = v x
    rw [retract_inv_representative, orbit_inv_representative, map_one]
    rfl
  continuous_toFun := by
    let s : C(G ⧸ H, G) := ⟨fun x ↦ (representative H hH x)⁻¹,
      (continuous_representative H hH).inv⟩
    exact s.continuous_precomp.comp continuous_subtypeVal
  continuous_invFun := continuous_subgroupCoinducedExtend H hH A hA

end TopRep
