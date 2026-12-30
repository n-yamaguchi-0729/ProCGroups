/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.ClosedShapiro.CochainExtension
public import Nyll.GaloisCohomology.ClosedShapiro.RetractionPrism

/-!
# Lifting a primitive from a closed subgroup

Suppose that restriction and evaluation of an ambient cocycle has
a primitive. Pull the primitive back along the retraction and add
the prism correction to obtain an actual ambient primitive.
-/

@[expose] public section

open CategoryTheory ContRepresentation TopRep
open ProCGroups.ContinuousMonoidHom (subtype)

noncomputable section

namespace ContinuousCohomology

universe u

attribute [local instance] TopRep.integralModuleOfRepresentation

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
variable (H : Subgroup G) (hH : IsClosed (H : Set G)) (A : TopRep.{u} ℤ H)

namespace ClosedShapiro

variable [LocallyCompactSpace H]

/-- The extension of a restricted cochain, after evaluation, is composition
with the projection in all coordinates. -/
theorem pullback_restriction (n : ℕ)
    (w : (homogeneousCochains.{0, u, u} (subgroupCoinduced H A)).X n)
    (a : Fin (n + 1) → G) :
    pullback H hH A n
        ((cochainsMap.{0, u, u} (subtype H) (subgroupCoinducedEval H A)).f n w) a =
      evaluate H A n w (project H hH ∘ a) :=
  evaluate_restriction H A n w (ProCGroups.ProC.ClosedCosets.retract H hH ∘ a)

include hH in
/-- A primitive after Shapiro evaluation gives a primitive in the ambient complex. -/
theorem exists_primitive (n : ℕ)
    (w : (homogeneousCochains.{0, u, u} (subgroupCoinduced H A)).X (n + 1))
    (hw : (homogeneousCochains.{0, u, u} (subgroupCoinduced H A)).d (n + 1) (n + 2) w = 0)
    (b : (homogeneousCochains.{0, u, u} A).X n)
    (hb : (homogeneousCochains.{0, u, u} A).d n (n + 1) b =
      (cochainsMap.{0, u, u} (subtype H) (subgroupCoinducedEval H A)).f (n + 1) w) :
    ∃ v, (homogeneousCochains.{0, u, u} (subgroupCoinduced H A)).d n (n + 1) v = w := by
  let z := evaluate H A (n + 1) w
  have hz : Tuple.faces z = 0 := by
    funext a
    rw [← evaluate_d, hw, evaluate_zero]
    rfl
  let P := correction H hH A n z + pullback H hH A n b
  have hP (h : H) (a : Fin (n + 1) → G) : P (fun i ↦ h.val * a i) = A.ρ h (P a) := by
    change correction H hH A n z (fun i ↦ h.val * a i) +
      pullback H hH A n b (fun i ↦ h.val * a i) =
        A.ρ h (correction H hH A n z a + pullback H hH A n b a)
    rw [map_add, correction_equivariant H hH A n z (evaluate_equivariant H A _ w),
      pullback_equivariant]
  refine ⟨coinduce H A n P hP, ?_⟩
  apply evaluate_injective
  apply ContinuousMap.ext
  intro a
  rw [evaluate_d, evaluate_coinduce]
  change Tuple.faces (⇑(correction H hH A n z) + ⇑(pullback H hH A n b)) a = z a
  rw [Tuple.faces_add, correction_faces H hH A n z hz, pullback_d, hb, pullback_restriction]
  exact sub_add_cancel _ _

end ClosedShapiro

end ContinuousCohomology
