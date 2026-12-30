/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.ClosedShapiro.CochainEvaluation

/-!
# Recovering a coinduced cochain from its evaluation

A continuous subgroup-equivariant tuple function gives a homogeneous
cochain with coinduced coefficients. Restriction via the Shapiro map
amounts to evaluating this function on subgroup tuples.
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

variable (n : ℕ) (z : C(Fin (n + 1) → G, A))
  (hz : ∀ (h : H) (a : Fin (n + 1) → G), z (fun i ↦ h.val * a i) = A.ρ h (z a))

/-- Translate a subgroup-equivariant tuple function by the ambient group. -/
def translate : C(Fin (n + 1) → G, subgroupCoinduced H A) := by
  let F : C((Fin (n + 1) → G) × G, A) :=
    ⟨fun t ↦ z (fun i ↦ t.2 * t.1 i), z.continuous.comp (continuous_pi fun i ↦
      continuous_snd.mul ((continuous_apply i).comp continuous_fst))⟩
  let f := Homeomorph.curry F
  have hf (a : Fin (n + 1) → G) (h : H) (g : G) : f a (h.val * g) = A.ρ h (f a g) := by
    change z (fun i ↦ h.val * g * a i) = A.ρ h (z (fun i ↦ g * a i))
    simp only [mul_assoc]
    exact hz h (fun i ↦ g * a i)
  exact ⟨fun a ↦ ⟨f a, hf a⟩, f.continuous.subtype_mk _⟩

/-- Translation gives an equivariant tuple for the ambient group. -/
theorem translate_equivariant (g : G) (a : Fin (n + 1) → G) :
    translate H A n z hz (fun i ↦ g * a i) =
      (subgroupCoinduced H A).ρ g (translate H A n z hz a) := by
  apply subgroupCoinduced_ext
  intro x
  change z (fun i ↦ x * (g * a i)) = z (fun i ↦ x * g * a i)
  simp only [mul_assoc]

/-- Reconstruct an actual homogeneous cochain by translation. -/
def coinduce : (homogeneousCochains.{0, u, u} (subgroupCoinduced H A)).X n :=
  homogeneousCochainOfTuple G (subgroupCoinduced H A) n (translate H A n z hz)
    (translate_equivariant H A n z hz)

/-- Reconstruction is inverse to evaluation on subgroup-equivariant tuples. -/
theorem evaluate_coinduce : evaluate H A n (coinduce H A n z hz) = z := by
  apply ContinuousMap.ext
  intro a
  change subgroupCoinducedValue H A 1
    (resolutionTupleHomeomorph G (subgroupCoinduced H A) (n + 1)
      (homogeneousCochainOfTuple G (subgroupCoinduced H A) n (translate H A n z hz)
        (translate_equivariant H A n z hz)).val a) = _
  rw [homogeneousCochainOfTuple_apply]
  change z (fun i ↦ 1 * a i) = z a
  simp only [one_mul]

/-- Evaluating the Shapiro cochain map in tuple coordinates is ordinary restriction. -/
theorem evaluate_restriction [LocallyCompactSpace H]
    (w : (homogeneousCochains.{0, u, u} (subgroupCoinduced H A)).X n)
    (a : Fin (n + 1) → H) :
    resolutionTupleHomeomorph H A (n + 1)
        (((cochainsMap.{0, u, u} (subtype H) (subgroupCoinducedEval H A)).f n) w).val a =
      evaluate H A n w (fun i ↦ (a i : G)) :=
  resolutionTupleHomeomorph_cochainsMap G (subgroupCoinduced H A) A
    (subtype H) (subgroupCoinducedEval H A) n w a

end ClosedShapiro

end ContinuousCohomology
