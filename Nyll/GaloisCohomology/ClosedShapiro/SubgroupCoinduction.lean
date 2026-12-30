/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Topologies.ContinuousMonoidHom
public import Nyll.GaloisCohomology.Topology.ContinuousRepresentationUniverseLift
public import Mathlib.RepresentationTheory.Continuous.TopRep

/-!
# Continuous coinduction from a subgroup

Use the compact-open topology on left-equivariant continuous functions
with the right-translation action. Evaluation at the identity gives the
coefficient morphism in the Shapiro map (Ribes–Zalesskii, §6.10).
-/

@[expose] public section

open CategoryTheory ContRepresentation
open ProCGroups.ContinuousMonoidHom (subtype)

noncomputable section

namespace TopRep

universe u

attribute [local instance] TopRep.integralModuleOfRepresentation

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (H : Subgroup G) (A : TopRep.{u} ℤ H)

/-- Coinduced representation attached to an arbitrary subgroup. -/
def subgroupCoinduced : TopRep.{u} ℤ G := by
  let X := ContRepresentation.coindV (subtype H) A.ρ
  let : Module ℤ X := X.module
  exact TopRep.of (X := X) (ContRepresentation.coind (subtype H) A.ρ)

/-- Continuous evaluation of a coinduced vector at an ambient group element. -/
def subgroupCoinducedValue (g : G) : subgroupCoinduced H A →L[ℤ] A where
  toFun f := f.val g
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (continuous_eval_const g).comp continuous_subtypeVal

/-- A coinduced vector is determined by all its values. -/
theorem subgroupCoinduced_ext {v w : subgroupCoinduced H A}
    (h : ∀ g, subgroupCoinducedValue H A g v = subgroupCoinducedValue H A g w) : v = w :=
  Subtype.ext (ContinuousMap.ext h)

/-- Evaluation at one is equivariant after restriction to the subgroup. -/
def subgroupCoinducedEval : TopRep.res H.subtype (subgroupCoinduced H A) ⟶ A := by
  let X := TopRep.res H.subtype (subgroupCoinduced H A)
  let t : ContIntertwiningMap X.ρ A.ρ :=
    { toContinuousLinearMap := subgroupCoinducedValue H A 1
      isIntertwining' := fun h ↦ by
        apply ContinuousLinearMap.ext
        intro v
        change v.val (1 * (h : G)) = A.ρ h (v.val 1)
        rw [one_mul]
        exact (congrArg v.val (mul_one (h : G))).symm.trans (v.property h 1) }
  exact ConcreteCategory.ofHom (C := TopRep ℤ H) t

/-- Coinduction has a jointly continuous action for locally compact ambient groups. -/
theorem subgroupCoinduced_action_continuous [LocallyCompactSpace G] :
    Continuous (fun t : G × subgroupCoinduced H A ↦ (subgroupCoinduced H A).ρ t.1 t.2) := by
  apply continuous_induced_rng.mpr
  change Continuous (fun t : G × subgroupCoinduced H A ↦
    ((subgroupCoinduced H A).ρ t.1 t.2).val)
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact continuous_eval.comp
    ((continuous_subtypeVal.comp (continuous_snd.comp continuous_fst)).prodMk
      (continuous_snd.mul (continuous_fst.comp continuous_fst)))

/-- Discrete coefficients remain discrete on coinduction over a compact group. -/
theorem subgroupCoinduced_discrete [CompactSpace G] [DiscreteTopology A] :
    DiscreteTopology (subgroupCoinduced H A) := by
  apply discreteTopology_of_isOpen_singleton_zero
  have he : ({0} : Set (subgroupCoinduced H A)) =
      (fun f : subgroupCoinduced H A ↦ f.val) ⁻¹'
        {f : C(G, A) | Set.MapsTo f Set.univ {0}} := by
    ext f
    constructor
    · rintro (rfl : f = 0)
      exact fun _ _ ↦ rfl
    · exact fun h ↦ subgroupCoinduced_ext H A fun g ↦ h (Set.mem_univ g)
  rw [he]
  exact (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ (isOpen_discrete _)).preimage
    continuous_subtypeVal

end TopRep
