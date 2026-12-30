/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.CompletedGroupAlgebra.ProfiniteModules.HomRestrictionSystem

/-!
# Gluing homomorphisms from a directed union

A compatible family of homomorphisms on a monotone directed family of
submodules determines a linear map on their union. Compatibility in the
second direction provides a value in the inverse limit.
-/

@[expose] public section

noncomputable section

namespace CompletedGroupAlgebra

namespace CompactOpenHom

open ProCGroups.InverseSystems

attribute [local instance] instAddCommGroupAddInverseLimit

variable {R : Type*} [Ring R] {I : Type*} [Preorder I] (S : InverseSystem (I := I))
  [∀ i, AddCommGroup (S.X i)] [IsAddGroupSystem S] [∀ i, Module R (S.X i)]
  [IsModuleSystem R S] [∀ i, IsTopologicalAddGroup (S.X i)]

variable {J : Type*} [Preorder J] {B : Type*} [AddCommGroup B] [TopologicalSpace B] [Module R B]
  (C : J → Submodule R B) (hC : Monotone C)

/-- Each submodule gives a homomorphism into the inverse limit. -/
def piece (f : (restrictionSystem S C hC).inverseLimit) (j : J) :
    CompactOpenHom R (C j) S.inverseLimit :=
  ofMap {
    toFun x := ⟨fun i ↦ f.val (i, j) x,
      fun i k h ↦ DFunLike.congr_fun (f.property (i, j) (k, j) ⟨h, le_rfl⟩) x⟩
    map_add' x y := Subtype.ext (funext fun i ↦ map_add (f.val (i, j)) x y)
    map_smul' r x := Subtype.ext (funext fun i ↦ map_smul (f.val (i, j)) r x)
    cont := by
      apply Continuous.subtype_mk
      exact continuous_pi fun i ↦ (f.val (i, j)).continuous }

/-- A piece is the restriction of each later piece. -/
theorem piece_inclusion (f : (restrictionSystem S C hC).inverseLimit) {j k : J} (h : j ≤ k)
    (x : C j) : piece S C hC f k (inclusion C hC h x) = piece S C hC f j x := by
  refine S.ext fun i ↦ ?_
  exact (S.map_id_apply i (f.val (i, k) (inclusion C hC h x))).symm.trans
    (DFunLike.congr_fun (f.property (i, j) (i, k) ⟨le_rfl, h⟩) x)

variable (hd : Directed (· ≤ ·) (id : J → J)) (hcov : ∀ x : B, ∃ j, x ∈ C j)

include hd in
/-- Under directedness the values of any two pieces agree on overlaps. -/
theorem piece_eq (f : (restrictionSystem S C hC).inverseLimit) {j k : J} {x : B}
    (hx : x ∈ C j) (hy : x ∈ C k) :
    piece S C hC f j ⟨x, hx⟩ = piece S C hC f k ⟨x, hy⟩ := by
  obtain ⟨l, hj, hk⟩ := hd j k
  exact (piece_inclusion S C hC f (show j ≤ l from hj) ⟨x, hx⟩).symm.trans
    (piece_inclusion S C hC f (show k ≤ l from hk) ⟨x, hy⟩)

/-- Value of a compatible family on the union, computed on any piece. -/
def gluedValue (f : (restrictionSystem S C hC).inverseLimit) (x : B) : S.inverseLimit :=
  piece S C hC f (hcov x).choose ⟨x, (hcov x).choose_spec⟩

include hd in
/-- The glued function restricts to the specified homomorphism on each submodule. -/
theorem gluedValue_eq (f : (restrictionSystem S C hC).inverseLimit) {j : J} {x : B}
    (hx : x ∈ C j) : gluedValue S C hC hcov f x = piece S C hC f j ⟨x, hx⟩ :=
  piece_eq S C hC hd f (hcov x).choose_spec hx

variable [DiscreteTopology B]

/-- The glued continuous homomorphism on a discrete module. -/
def glue (f : (restrictionSystem S C hC).inverseLimit) : CompactOpenHom R B S.inverseLimit :=
  ofMap {
    toFun := gluedValue S C hC hcov f
    map_add' := by
      intro x y
      obtain ⟨j, hx⟩ := hcov x
      obtain ⟨k, hy⟩ := hcov y
      obtain ⟨l, hj, hk⟩ := hd j k
      have hx' : x ∈ C l := hC hj hx
      have hy' : y ∈ C l := hC hk hy
      rw [gluedValue_eq S C hC hd hcov f ((C l).add_mem hx' hy'),
        gluedValue_eq S C hC hd hcov f hx', gluedValue_eq S C hC hd hcov f hy']
      exact map_add (piece S C hC f l) ⟨x, hx'⟩ ⟨y, hy'⟩
    map_smul' := by
      intro r x
      obtain ⟨j, hx⟩ := hcov x
      change gluedValue S C hC hcov f (r • x) = r • gluedValue S C hC hcov f x
      rw [gluedValue_eq S C hC hd hcov f ((C j).smul_mem r hx),
        gluedValue_eq S C hC hd hcov f hx]
      exact map_smul (piece S C hC f j) r ⟨x, hx⟩
    cont := continuous_of_discreteTopology }

end CompactOpenHom

end CompletedGroupAlgebra
