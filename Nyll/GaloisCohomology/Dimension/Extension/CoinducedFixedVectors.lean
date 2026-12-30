/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.FiniteQuotientCohomology.QuotientInvariants
public import Nyll.GaloisCohomology.Dimension.Extension.CoinducedInsertion

/-!
# A contraction for fixed vectors of the coinduced representation

Insert the coset of the evaluation point. Translation by an element
of the normal subgroup does not change that coset, so the resulting
function is again a fixed vector.
-/

@[expose] public section

noncomputable section

namespace ContinuousCohomology

open TopRep

universe u

namespace CoinducedContraction

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
variable (K : Subgroup G) [K.Normal] (A : TopRep.{u} ℤ G) (n : ℕ)
variable (f : C(Fin (n + 2) → G ⧸ K, quotientInvariants A.coind₁ K))

/-- Insert the image of the evaluation point under the quotient homomorphism. -/
def insertCoset : C(Fin (n + 1) → G ⧸ K, C(G, A)) :=
  insertVertex (QuotientGroup.mk' K) QuotientGroup.continuous_mk
    ⟨fun a ↦ (f a).val, continuous_subtypeVal.comp f.continuous⟩

/-- Insertion of the quotient coordinate preserves the fixed-vector condition. -/
theorem insertCoset_fixed (a : Fin (n + 1) → G ⧸ K) :
    insertCoset K A n f a ∈ subgroupFixed A.coind₁ K := by
  intro k
  apply ContinuousMap.ext
  intro x
  let q := QuotientGroup.mk' K
  have hk : q k.val = 1 := (QuotientGroup.eq_one_iff k.val).mpr k.property
  change A.ρ k.val ((f (Tuple.prepend (q (k.val⁻¹ * x)) a)).val (k.val⁻¹ * x)) =
    (f (Tuple.prepend (q x) a)).val x
  rw [map_mul q, map_inv q, hk, inv_one, one_mul]
  exact congrArg (fun v : C(G, A) ↦ v x) ((f (Tuple.prepend (q x) a)).property k)

/-- The primitive taking values in the quotient representation on fixed vectors. -/
def quotient : C(Fin (n + 1) → G ⧸ K, quotientInvariants A.coind₁ K) :=
  ⟨fun a ↦ ⟨insertCoset K A n f a, insertCoset_fixed K A n f a⟩,
    (insertCoset K A n f).continuous.subtype_mk _⟩

/-- The insertion is equivariant for the quotient action. -/
theorem quotient_equivariant
    (hf : ∀ (s : G ⧸ K) (a : Fin (n + 2) → G ⧸ K),
      f (fun i ↦ s * a i) = (quotientInvariants A.coind₁ K).ρ s (f a))
    (s : G ⧸ K) (a : Fin (n + 1) → G ⧸ K) :
    quotient K A n f (fun i ↦ s * a i) =
      (quotientInvariants A.coind₁ K).ρ s (quotient K A n f a) := by
  let q := QuotientGroup.mk' K
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective K s
  apply Subtype.ext
  apply ContinuousMap.ext
  intro x
  let b := Tuple.prepend (q (g⁻¹ * x)) a
  have he : (fun i ↦ q g * b i) = Tuple.prepend (q x) (fun i ↦ q g * a i) := by
    change (fun y ↦ q g * y) ∘ Tuple.prepend (q (g⁻¹ * x)) a = _
    rw [Tuple.comp_prepend, ← map_mul q, mul_inv_cancel_left]
    rfl
  have h := congrArg (fun v : quotientInvariants A.coind₁ K ↦ v.val x) (hf (q g) b)
  rw [he] at h
  exact h

/-- The primitive has the given cocycle as its boundary. -/
theorem quotient_faces (hc : ∀ a, Tuple.faces f a = 0) (a : Fin (n + 2) → G ⧸ K) :
    Tuple.faces (quotient K A n f) a = f a := by
  apply Subtype.ext
  apply ContinuousMap.ext
  intro x
  let e : quotientInvariants A.coind₁ K →+ A :=
    { toFun := fun v ↦ v.val x
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  exact eval_boundary e (QuotientGroup.mk' K x) f (quotient K A n f) (fun _ ↦ rfl) hc a

end CoinducedContraction

end ContinuousCohomology
