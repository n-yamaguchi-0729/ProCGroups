/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.ProP.FiniteCyclicCarryCocycle
public import Nyll.GaloisCohomology.ProP.FiniteCyclicBarPeriodicH2Comparison
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.FiniteCyclic
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
public import Mathlib.RepresentationTheory.Rep.Basic

/-!
# Vanishing of a coefficient-changed cyclic carry class

A coefficient morphism sends the carry cocycle of a fixed element to the carry
cocycle of its image. If that image is the norm of an actual element in the
target representation, the resulting degree-two cohomology class is zero.
-/

@[expose] public section

open CategoryTheory

namespace ClassFieldTower.Cohomology

universe u

variable {R G : Type u} [CommRing R] [CommGroup G] [Fintype G]

/-- A concrete norm preimage kills the coefficient-changed cyclic carry class. -/
theorem finiteCyclicCarry_coefficientMap_eq_zero_of_norm
    (A B : Rep R G) (g : G) (hg : ∀ x : G, x ∈ Subgroup.zpowers g)
    (φ : A ⟶ B)
    (a : LinearMap.ker (Rep.applyAsHom A g - 𝟙 A).hom.toLinearMap)
    (b : B) (hb : B.norm.asHom.hom b = φ.hom a.val) :
    groupCohomology.map (MonoidHom.id G) φ 2
        (groupCohomology.H2π A (finiteCyclicCarryTwoCocycle A g hg a)) = 0 := by
  have ha : A.ρ g a.val = a.val := by
    have hzero := a.property
    change A.ρ g a.val - a.val = 0 at hzero
    exact sub_eq_zero.mp hzero
  let aB : LinearMap.ker (Rep.applyAsHom B g - 𝟙 B).hom.toLinearMap :=
    ⟨φ.hom a.val, by
      change B.ρ g (φ.hom a.val) - φ.hom a.val = 0
      rw [← Rep.hom_comm_apply φ g a.val, ha, sub_self]⟩
  have hcarry :
      groupCohomology.mapCocycles₂ (MonoidHom.id G) φ
          (finiteCyclicCarryTwoCocycle A g hg a) =
        finiteCyclicCarryTwoCocycle B g hg aB := by
    apply Subtype.ext
    funext xy
    change φ.hom (finiteCyclicCarry g hg xy.1 xy.2 • a.val) =
      finiteCyclicCarry g hg xy.1 xy.2 • φ.hom a.val
    exact map_nsmul φ.hom (finiteCyclicCarry g hg xy.1 xy.2) a.val
  rw [groupCohomology.H2π_comp_map_apply, hcarry,
    H2π_finiteCyclicCarryTwoCocycle]
  apply (Rep.FiniteCyclicGroup.groupCohomologyπEven_eq_zero_iff
    B g hg 2 (by decide) aB).2
  exact ⟨b, hb⟩

end ClassFieldTower.Cohomology
