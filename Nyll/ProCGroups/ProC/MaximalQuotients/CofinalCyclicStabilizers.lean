/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.ProC.ClosedInertiaFamilies

/-! # Recognition of closed subgroups from cofinal cyclic stabilizer counts -/

@[expose] public section

noncomputable section

namespace ProCGroups.ProC

universe u v

variable {A : Type u} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
  [CompactSpace A] [TotallyDisconnectedSpace A]
  {S T : Type v} [Finite S] [Finite T]

/-- Finite-level orbit counts distinguish the original closed subgroups.
It suffices to use a cofinal system of finite abelian covers. In particular,
the comparison does not require a simultaneous choice of finite-level cusp
labels. -/
theorem range_closedSubgroup_eq_of_cofinal_cyclic_stabilizer_counts
    (I : S → ClosedSubgroup A) (J : T → ClosedSubgroup A)
    (hlevels : ∀ U : OpenNormalSubgroup A, ∃ V : OpenNormalSubgroup A, V ≤ U ∧
      ∃ (X Y : Type v) (_ : Finite X) (_ : Finite Y)
        (aX : MulAction (A ⧸ (V : Subgroup A)) X)
        (aY : MulAction (A ⧸ (V : Subgroup A)) Y),
        let q := QuotientGroup.mk' (V : Subgroup A)
        let G := A ⧸ (V : Subgroup A)
        let _ : MulAction G X := aX
        let _ : MulAction G Y := aY
        Set.range (fun i => (I i : Subgroup A).map q) =
          Set.range (MulAction.stabilizer G : X → Subgroup G) ∧
        Set.range (fun j => (J j : Subgroup A).map q) =
          Set.range (MulAction.stabilizer G : Y → Subgroup G) ∧
        (∀ x : X, IsCyclic (MulAction.stabilizer G x)) ∧
        (∀ y : Y, IsCyclic (MulAction.stabilizer G y)) ∧
        (∀ H : Subgroup G,
          Nat.card (MulAction.orbitRel.Quotient H X) =
            Nat.card (MulAction.orbitRel.Quotient H Y))) :
    Set.range I = Set.range J := by
  apply range_closedSubgroup_eq_of_finite_quotient_images I J
  intro U
  obtain ⟨V, hVU, X, Y, hfinX, hfinY, aX, aY, hI, hJ, hcX, hcY, horbits⟩ := hlevels U
  let : Finite X := hfinX
  let : Finite Y := hfinY
  let : MulAction (A ⧸ (V : Subgroup A)) X := aX
  let : MulAction (A ⧸ (V : Subgroup A)) Y := aY
  have hstabilizers := MulAction.range_stabilizer_eq_of_subgroup_orbit_counts hcX hcY horbits
  have hV :
      Set.range (fun i => (I i : Subgroup A).map (QuotientGroup.mk' (V : Subgroup A))) =
        Set.range (fun j => (J j : Subgroup A).map (QuotientGroup.mk' (V : Subgroup A))) :=
    hI.trans (hstabilizers.trans hJ.symm)
  ext B
  constructor
  · rintro ⟨i, rfl⟩
    have hi := Set.mem_range_self (f := fun i => (I i : Subgroup A).map
      (QuotientGroup.mk' (V : Subgroup A))) i
    rw [hV] at hi
    obtain ⟨j, hj⟩ := hi
    exact ⟨j, quotient_image_eq_of_le hVU (J j : Subgroup A) (I i : Subgroup A) hj⟩
  · rintro ⟨j, rfl⟩
    have hj := Set.mem_range_self (f := fun j => (J j : Subgroup A).map
      (QuotientGroup.mk' (V : Subgroup A))) j
    rw [← hV] at hj
    obtain ⟨i, hi⟩ := hj
    exact ⟨i, quotient_image_eq_of_le hVU (I i : Subgroup A) (J j : Subgroup A) hi⟩

end ProCGroups.ProC
