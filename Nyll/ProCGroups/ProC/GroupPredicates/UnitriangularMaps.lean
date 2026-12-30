/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.ProC.GroupPredicates.UpperUnitriangular
public import Nyll.ProCGroups.ProC.GroupPredicates.ProfiniteLinearGroups

/-!
# Topology and functoriality of upper unitriangular groups

Unitriangular matrices form a closed subgroup of GL over a Hausdorff
topological ring. Entrywise ring homomorphisms induce homomorphisms of
unitriangular groups, preserving continuity and surjectivity.
-/

@[expose] public section

namespace ProCGroups.upperUnitriangular

open Matrix

variable (n : Type*) [Fintype n] [LinearOrder n] {R S : Type*}
  [CommRing R] [CommRing S]

/-- The subgroup homomorphism induced by a ring homomorphism. -/
def map (f : R →+* S) : upperUnitriangular n R →* upperUnitriangular n S :=
  ((GeneralLinearGroup.map f).comp (upperUnitriangular n R).subtype).codRestrict
    (upperUnitriangular n S) (by
      intro A
      constructor
      · intro i j hij
        change f (A.val.val i j) = 0
        rw [A.property.1 hij, map_zero]
      · intro i
        change f (A.val.val i i) = 1
        rw [A.property.2, map_one])

/-- The induced homomorphism applies the ring map entrywise. -/
theorem map_apply (f : R →+* S) (A : upperUnitriangular n R) (i j : n) :
    (map n f A).val.val i j = f (A.val.val i j) :=
  rfl

/-- Surjectivity on entries gives surjectivity on unitriangular matrices. -/
theorem map_surjective (f : R →+* S) (hf : Function.Surjective f) :
    Function.Surjective (map n f) := by
  intro A
  choose x hx using fun ij ↦ hf (entriesEquiv n S A ij)
  obtain ⟨B, hb⟩ := (entriesEquiv n R).surjective x
  refine ⟨B, (entriesEquiv n S).injective ?_⟩
  funext ij
  exact (congrArg f (congrFun hb ij)).trans (hx ij)

/-- Entrywise continuity gives continuity on the unitriangular groups. -/
theorem continuous_map [TopologicalSpace R] [TopologicalSpace S] (f : R →+* S)
    (hf : Continuous f) : Continuous (map n f) :=
  (hf.generalLinearGroup_map.comp continuous_subtypeVal).subtype_mk _

/-- The conditions on and below the diagonal define a closed subgroup. -/
theorem isClosed (R : Type*) [CommRing R] [TopologicalSpace R] [T1Space R] :
    IsClosed (upperUnitriangular n R : Set (GL n R)) := by
  have hc (i j : n) : Continuous (fun A : GL n R ↦ A.val i j) :=
    (show Continuous (Units.val : GL n R → Matrix n n R) from
      Units.continuous_val).matrix_elem i j
  have he : (upperUnitriangular n R : Set (GL n R)) =
      (⋂ i, ⋂ j, ⋂ _ : j < i, {A : GL n R | A.val i j = 0}) ∩
        (⋂ i, {A : GL n R | A.val i i = 1}) := by
    ext A
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨fun _ _ hij ↦ h.1 hij, h.2⟩,
      fun h ↦ ⟨fun i j hij ↦ h.1 i j hij, h.2⟩⟩
  rw [he]
  exact (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
    isClosed_singleton.preimage (hc i j)).inter
      (isClosed_iInter fun i ↦ isClosed_singleton.preimage (hc i i))

end ProCGroups.upperUnitriangular
