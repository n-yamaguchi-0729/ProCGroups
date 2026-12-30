/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.ProC.GroupPredicates.FinitePGroupDerivedLength
public import Nyll.ProCGroups.ProC.InverseLimits.Predicates
public import Nyll.ProCGroups.ProC.InverseLimits.FiniteQuotients
public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Basic

/-!
# A nonsolvable pro-p group for every prime

The product of the finite p-groups of increasing derived length is
pro-p. If the product had finite derived length, every factor would
have that same bound.
-/

@[expose] public section

namespace ProCGroups.ProC

open FiniteGroupClass

/-- There exists a pro-p group which is not solvable as an abstract group. -/
theorem exists_proP_not_solvable (p : ℕ) [Fact p.Prime] :
    ∃ G : ProfiniteGrp.{0}, HasPGroupOpenNormalBasis p G ∧ ¬Group.IsSolvable G := by
  classical
  choose A g h using exists_pGroup_derived_length p
  let : ∀ i, TopologicalSpace (A i) := fun _ ↦ ⊥
  have : ∀ i, DiscreteTopology (A i) := fun _ ↦ ⟨rfl⟩
  have : ∀ i, Finite (A i) := fun i ↦ (h i).1.1
  have hC := (pGroup_fullFormation p).melnikovFormation.formation
  refine ⟨ProfiniteGrp.of (∀ i, A i), ?_, ?_⟩
  · exact HasOpenNormalBasisInClass.pi hC fun i ↦
      HasOpenNormalBasisInClass.of_finite_discrete hC.quotientClosed (h i).1
  · intro hs
    obtain ⟨n, hn⟩ := (Group.isSolvable_def (∀ i, A i)).mp hs
    have hsurj : Function.Surjective (Pi.evalMonoidHom A n) :=
      fun a ↦ ⟨Pi.mulSingle n a, Pi.mulSingle_eq_same _ _⟩
    apply (h n).2.1
    rw [← Subgroup.map_derivedSeries_eq hsurj, hn, Subgroup.map_bot]

/-- **Ribes–Zalesskii, Exercise 2.1.7.** The same group witnesses
both failures, pronilpotent without being nilpotent and prosolvable
without being solvable. -/
theorem exists_pronilpotent_prosolvable_counterexample :
    ∃ G : ProfiniteGrp.{0}, HasOpenNormalBasisInClass nilpotent G ∧
      ¬Group.IsNilpotent G ∧ HasOpenNormalBasisInClass solvable G ∧ ¬Group.IsSolvable G := by
  obtain ⟨G, hp, hs⟩ := exists_proP_not_solvable 2
  change HasOpenNormalBasisInClass (pGroup 2) G at hp
  exact ⟨G, hp.mono pGroup_to_nilpotent, fun _ ↦ hs inferInstance,
    hp.mono pGroup_to_solvable, hs⟩

end ProCGroups.ProC
