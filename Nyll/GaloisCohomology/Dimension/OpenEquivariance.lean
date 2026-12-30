/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.Dimension.CoinductionUnit

/-!
# Extending equivariance to an open subgroup

A finite set of continuous functions on a compact group, with values in
a discrete representation, is equivariant for an open subgroup containing
any subgroup for which the functions were already equivariant.
-/

@[expose] public section

noncomputable section
universe u
open CategoryTheory ContRepresentation

namespace TopRep

attribute [local instance] TopRep.integralModuleOfRepresentation

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

variable (A : TopRep.{u} ℤ G) (H : Subgroup G)

/-- Subgroup preserving the equivariance identities of a family of functions. -/
def equivarianceSubgroup (s : Set (coinducedRestriction H A)) : Subgroup G where
  carrier := {g | ∀ v ∈ s, ∀ k : G, v.val (g * k) = A.ρ g (v.val k)}
  one_mem' := fun v _ k ↦ by rw [one_mul, map_one]; rfl
  mul_mem' := by
    intro g h hg hh v hv k
    rw [mul_assoc, hg v hv, hh v hv]
    exact (congrArg (fun t : A →L[ℤ] A ↦ t (v.val k)) (map_mul A.ρ g h)).symm
  inv_mem' := by
    intro g hg v hv k
    have he := hg v hv (g⁻¹ * k)
    rw [mul_inv_cancel_left] at he
    have hm := congrArg (fun t : A →L[ℤ] A ↦ t (v.val (g⁻¹ * k))) (map_mul A.ρ g⁻¹ g)
    rw [inv_mul_cancel, map_one] at hm
    exact hm.trans (congrArg (A.ρ g⁻¹) he.symm)

/-- The equivariance subgroup contains the original subgroup. -/
theorem le_equivarianceSubgroup (s : Set (coinducedRestriction H A)) :
    H ≤ equivarianceSubgroup A H s :=
  fun g hg v _ k ↦ v.property ⟨g, hg⟩ k

variable [CompactSpace G] [DiscreteTopology A]
  (hA : Continuous (fun t : G × A ↦ A.ρ t.1 t.2))

include hA in
/-- The equivariance condition on a single function is open. -/
theorem isOpen_equivariance (v : coinducedRestriction H A) :
    IsOpen {g : G | ∀ k : G, v.val (g * k) = A.ρ g (v.val k)} := by
  let f : C(G × G, A) :=
    ⟨fun t ↦ v.val (t.1 * t.2) - A.ρ t.1 (v.val t.2),
      (v.val.continuous.comp continuous_mul).sub
        (hA.comp (continuous_fst.prodMk (v.val.continuous.comp continuous_snd)))⟩
  have ho := (ContinuousMap.isOpen_setOfPred_mapsTo (isCompact_univ (X := G))
    (isOpen_discrete ({0} : Set A))).preimage f.curry.continuous
  have he : {g : G | ∀ k : G, v.val (g * k) = A.ρ g (v.val k)} =
      f.curry ⁻¹' {c | Set.MapsTo c Set.univ ({0} : Set A)} := by
    ext g
    exact ⟨fun h k _ ↦ sub_eq_zero.mpr (h k), fun h k ↦ sub_eq_zero.mp (h (Set.mem_univ k))⟩
  exact he.symm ▸ ho

include hA in
/-- A finite family admits a common open equivariance subgroup. -/
theorem isOpen_equivarianceSubgroup (s : Set (coinducedRestriction H A)) (hs : s.Finite) :
    IsOpen (equivarianceSubgroup A H s : Set G) := by
  have : Finite s := hs
  have he : (equivarianceSubgroup A H s : Set G) =
      ⋂ v : s, {g : G | ∀ k : G, v.val.val (g * k) = A.ρ g (v.val.val k)} := by
    ext g
    exact ⟨fun h ↦ Set.mem_iInter.mpr fun v ↦ h _ v.property,
      fun h v hv ↦ Set.mem_iInter.mp h ⟨v, hv⟩⟩
  rw [he]
  exact isOpen_iInter_of_finite fun v ↦ isOpen_equivariance A H hA v.val

include hA in
/-- A finite set of coinduced vectors is already defined over one open overgroup. -/
theorem exists_open_coinduced_preimages (s : Set (coinducedRestriction H A)) (hs : s.Finite) :
    ∃ (U : OpenSubgroup G) (h : H ≤ U.toSubgroup),
      ∀ v ∈ s, ∃ w : coinducedRestriction U.toSubgroup A, coinducedInclusion A h w = v := by
  let U : OpenSubgroup G :=
    ⟨equivarianceSubgroup A H s, isOpen_equivarianceSubgroup A H hA s hs⟩
  refine ⟨U, le_equivarianceSubgroup A H s, fun v hv ↦ ?_⟩
  exact ⟨⟨v.val, fun g k ↦ g.property v hv k⟩, rfl⟩

end TopRep
