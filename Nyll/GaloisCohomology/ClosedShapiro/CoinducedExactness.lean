/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.ClosedShapiro.CoinducedFunctor
public import Nyll.GaloisCohomology.ClosedShapiro.CoinducedCoordinates

/-!
# Exactness of coinduction for closed subgroups

For a discrete target, choose preimages on a right transversal and
extend equivariantly. This proves exactness without any torsion or
finite-index hypothesis (Ribes–Zalesskii, Proposition 6.10.4(b)).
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
variable (H : Subgroup G) (hH : IsClosed (H : Set G)) {A B D : TopRep.{u} ℤ H}

open ProCGroups.ProC.ClosedCosets

variable [DiscreteTopology B] (hA : Continuous (fun t : H × A ↦ A.ρ t.1 t.2))

include hH hA

/-- A coinduced vector lifts precisely when its values lift. -/
theorem subgroupCoinducedMap_mem_range (φ : A ⟶ B) (v : subgroupCoinduced H B) :
    v ∈ Set.range (subgroupCoinducedMap H φ) ↔ ∀ g, v.val g ∈ Set.range φ := by
  constructor
  · rintro ⟨w, rfl⟩ g
    exact ⟨w.val g, rfl⟩
  intro hv
  let s : C(G ⧸ H, G) := ⟨fun x ↦ (representative H hH x)⁻¹,
    (continuous_representative H hH).inv⟩
  let b : C(B, A) := ⟨Function.invFun φ, continuous_of_discreteTopology⟩
  let w := subgroupCoinducedExtend H hH A hA (b.comp (v.val.comp s))
  refine ⟨w, subgroupCoinduced_ext H B ?_⟩
  intro g
  change φ.hom (A.ρ (retract H hH g) (Function.invFun φ (v.val (s (orbit H g))))) = v.val g
  have he : φ.hom (Function.invFun φ (v.val (s (orbit H g)))) = v.val (s (orbit H g)) :=
    Function.invFun_eq (hv _)
  rw [φ.hom.isIntertwining, he]
  exact (v.property (retract H hH g) (s (orbit H g))).symm.trans
    (congrArg v.val (mul_inv_cancel_right g _))

/-- Coinduction preserves surjections of discrete modules. -/
theorem subgroupCoinducedMap_surjective (φ : A ⟶ B) (hφ : Function.Surjective φ) :
    Function.Surjective (subgroupCoinducedMap H φ) :=
  fun v ↦ (subgroupCoinducedMap_mem_range H hH hA φ v).mpr fun g ↦ hφ (v.val g)

/-- Pointwise exactness survives coinduction from a closed subgroup. -/
theorem subgroupCoinducedMap_exact (φ : A ⟶ B) (ψ : B ⟶ D) (h : Function.Exact φ ψ) :
    Function.Exact (subgroupCoinducedMap H φ) (subgroupCoinducedMap H ψ) := by
  intro v
  rw [subgroupCoinducedMap_mem_range H hH hA]
  constructor
  · intro hv g
    apply (h _).mp
    exact congrArg (subgroupCoinducedValue H D g) hv
  · intro hv
    exact subgroupCoinduced_ext H D fun g ↦ (h _).mpr (hv g)

end TopRep
