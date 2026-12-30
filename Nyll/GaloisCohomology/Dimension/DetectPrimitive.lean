/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.ClosedShapiro.CocycleCriteria
public import Nyll.GaloisCohomology.Topology.ContinuousEquivariantTupleLifting

/-!
# Detecting a primitive along an injective coefficient map
-/

@[expose] public section

noncomputable section
universe u
open CategoryTheory TopRep AddCommGroup

namespace ContinuousCohomology

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

variable {A B D : TopRep.{u} ℤ G}

/-- A primitive whose image is a primitive after injective coefficient change
already exhibits vanishing in the original coefficients. -/
theorem π_eq_zero_of_mapped_boundary [LocallyCompactSpace G] (j : D ⟶ B)
    (hj : Function.Injective j) (n : ℕ) (z : cocycles.{0, u, u} D (n + 1))
    (b : (homogeneousCochains.{0, u, u} D).X n)
    (hb : (homogeneousCochains.{0, u, u} B).d n (n + 1)
        ((cochainsMap.{0, u, u} (X := D) (Y := B) (ContinuousMonoidHom.id G) j).f n b) =
      (homogeneousCochains.{0, u, u} B).iCycles (n + 1)
        (cocyclesMap.{0, u, u} (X := D) (Y := B) (ContinuousMonoidHom.id G) j (n + 1) z)) :
    π.{0, u, u} D (n + 1) z = 0 := by
  let ψ := cochainsMap.{0, u, u} (X := D) (Y := B) (ContinuousMonoidHom.id G) j
  have hd : (homogeneousCochains D).d n (n + 1) b = (homogeneousCochains D).iCycles (n + 1) z := by
    refine homogeneousCochains_map_injective G D B j hj (n + 1) ?_
    have hψ : (homogeneousCochains B).d n (n + 1) (ψ.f n b) =
        ψ.f (n + 1) ((homogeneousCochains D).d n (n + 1) b) :=
      ConcreteCategory.congr_hom (ψ.comm n (n + 1)) b
    have hi := cochainOfMappedCocycle (X := D) (Y := B) (ContinuousMonoidHom.id G) j (n + 1) z
    exact hψ.symm.trans (hb.trans hi)
  exact π_eq_zero_of_boundary D n z b hd

end ContinuousCohomology
