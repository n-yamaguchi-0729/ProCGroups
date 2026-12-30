/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.ClosedShapiro.AlternatingFaces
public import Nyll.GaloisCohomology.ClosedShapiro.SubgroupCoinduction
public import Nyll.GaloisCohomology.Topology.ContinuousCochainTuples

/-!
# Evaluation of homogeneous cochains with coinduced coefficients

Evaluation at one identifies the cochain with a subgroup-equivariant
tuple function on the ambient group. The cochain can be recovered by
translation, and the differential is given by alternating faces.
-/

@[expose] public section

open CategoryTheory ContRepresentation TopRep
open ProCGroups.ContinuousMonoidHom (subtype)

noncomputable section

namespace ContinuousCohomology

universe u

attribute [local instance] TopRep.integralModuleOfRepresentation

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G]
variable (H : Subgroup G) (A : TopRep.{u} ℤ H)

namespace ClosedShapiro

/-- Evaluate the value of an ambient tuple cochain at one. -/
def evaluate (n : ℕ) (w : (homogeneousCochains.{0, u, u} (subgroupCoinduced H A)).X n) :
    C(Fin (n + 1) → G, A) :=
  ⟨fun a ↦ subgroupCoinducedValue H A 1
      (resolutionTupleHomeomorph G (subgroupCoinduced H A) (n + 1) w.val a),
    (subgroupCoinducedValue H A 1).continuous.comp
      (resolutionTupleHomeomorph G (subgroupCoinduced H A) (n + 1) w.val).continuous⟩

/-- Translating a tuple recovers evaluation at an arbitrary group element. -/
theorem evaluate_translate (n : ℕ)
    (w : (homogeneousCochains.{0, u, u} (subgroupCoinduced H A)).X n)
    (g : G) (a : Fin (n + 1) → G) :
    evaluate H A n w (fun i ↦ g * a i) = subgroupCoinducedValue H A g
      (resolutionTupleHomeomorph G (subgroupCoinduced H A) (n + 1) w.val a) := by
  have h := congrArg (subgroupCoinducedValue H A 1)
    (homogeneousCochain_tuple_equivariant G (subgroupCoinduced H A) n w g a)
  change evaluate H A n w (fun i ↦ g * a i) =
    (resolutionTupleHomeomorph G (subgroupCoinduced H A) (n + 1) w.val a).val (1 * g) at h
  rwa [one_mul] at h

/-- Evaluation of homogeneous cochains is injective. -/
theorem evaluate_injective (n : ℕ) : Function.Injective (evaluate H A n) := by
  intro v w h
  apply Subtype.ext
  apply (resolutionTupleHomeomorph G (subgroupCoinduced H A) (n + 1)).injective
  apply ContinuousMap.ext
  intro a
  apply subgroupCoinduced_ext
  intro g
  rw [← evaluate_translate, ← evaluate_translate, h]

/-- Evaluation retains the subgroup equivariance. -/
theorem evaluate_equivariant (n : ℕ)
    (w : (homogeneousCochains.{0, u, u} (subgroupCoinduced H A)).X n)
    (h : H) (a : Fin (n + 1) → G) :
    evaluate H A n w (fun i ↦ (h : G) * a i) = A.ρ h (evaluate H A n w a) := by
  rw [evaluate_translate]
  let v := resolutionTupleHomeomorph G (subgroupCoinduced H A) (n + 1) w.val a
  exact (congrArg v.val (mul_one (h : G))).symm.trans (v.property h 1)

/-- Evaluation sends zero to zero. -/
theorem evaluate_zero (n : ℕ) : evaluate H A n 0 = 0 := by
  apply ContinuousMap.ext
  intro a
  change subgroupCoinducedValue H A 1
    (resolutionTupleContinuousLinearEquiv G (subgroupCoinduced H A) (n + 1) 0 a) = 0
  rw [map_zero, zero_apply, map_zero]

/-- Alternating faces calculate the differential after evaluation. -/
theorem evaluate_d (n : ℕ)
    (w : (homogeneousCochains.{0, u, u} (subgroupCoinduced H A)).X n)
    (a : Fin (n + 2) → G) :
    evaluate H A (n + 1)
      ((homogeneousCochains.{0, u, u} (subgroupCoinduced H A)).d n (n + 1) w) a =
      Tuple.faces (evaluate H A n w) a := by
  rw [homogeneousCochains.d_eq]
  change subgroupCoinducedValue H A 1
    (resolutionTupleHomeomorph G (subgroupCoinduced H A) (n + 2)
      ((TopRep.d.{0, u, u} (subgroupCoinduced H A) (n + 1)).hom w.val) a) = _
  rw [resolutionTupleHomeomorph_d, map_sum]
  simp only [map_zsmul]
  rfl

end ClosedShapiro

end ContinuousCohomology
