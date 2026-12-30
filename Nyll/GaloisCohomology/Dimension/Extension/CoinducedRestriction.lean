/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.ProC.Quotients.EquivariantRetraction
public import Nyll.GaloisCohomology.Dimension.Extension.CoinducedInsertion

/-!
# A contraction after restriction to a closed subgroup

The projection of an evaluation point onto the subgroup varies
continuously and is equivariant for left multiplication. Use this
projection as the inserted vertex in the subgroup cochain complex.
-/

@[expose] public section

noncomputable section

namespace ContinuousCohomology

open TopRep

universe u

namespace CoinducedContraction

open ProCGroups.ProC.ClosedCosets

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
variable (K : Subgroup G) (hK : IsClosed (K : Set G)) (A : TopRep.{u} ℤ G) (n : ℕ)
variable (f : C(Fin (n + 2) → K, res K.subtype A.coind₁))

/-- Primitive obtained by inserting the subgroup retraction at the evaluation point. -/
def restricted : C(Fin (n + 1) → K, res K.subtype A.coind₁) :=
  insertVertex (retract K hK) (continuous_retract K hK) f

/-- Equivariance of the retraction gives equivariance of the primitive. -/
theorem restricted_equivariant
    (hf : ∀ (k : K) (a : Fin (n + 2) → K),
      f (fun i ↦ k * a i) = (res K.subtype A.coind₁).ρ k (f a))
    (k : K) (a : Fin (n + 1) → K) :
    restricted K hK A n f (fun i ↦ k * a i) =
      (res K.subtype A.coind₁).ρ k (restricted K hK A n f a) := by
  apply ContinuousMap.ext
  intro x
  let b := Tuple.prepend (retract K hK (k.val⁻¹ * x)) a
  have he : (fun i ↦ k * b i) =
      Tuple.prepend (retract K hK x) (fun i ↦ k * a i) := by
    change (fun y ↦ k * y) ∘ Tuple.prepend (retract K hK (k.val⁻¹ * x)) a = _
    rw [Tuple.comp_prepend, ← retract_mul, mul_inv_cancel_left]
    rfl
  have h := congrArg (fun v : C(G, A) ↦ v x) (hf k b)
  rw [he] at h
  exact h

/-- The restricted primitive has the required boundary on each tuple. -/
theorem restricted_faces (hc : ∀ a, Tuple.faces f a = 0) (a : Fin (n + 2) → K) :
    Tuple.faces (restricted K hK A n f) a = f a := by
  apply ContinuousMap.ext
  intro x
  let e : res K.subtype A.coind₁ →+ A :=
    { toFun := fun v ↦ v x
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  exact eval_boundary e (retract K hK x) f (restricted K hK A n f) (fun _ ↦ rfl) hc a

end CoinducedContraction

end ContinuousCohomology
