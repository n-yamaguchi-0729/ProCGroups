/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.ProC.Quotients.EquivariantRetraction
public import Nyll.GaloisCohomology.ClosedShapiro.CochainReconstruction

/-!
# Extending cochains along an equivariant retraction

Pull back the subgroup cochain along the retraction vertex by
vertex. Its equivariance gives the required coinduced cochain,
and pullback commutes with alternating faces.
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

open ProCGroups.ProC.ClosedCosets

variable [LocallyCompactSpace H] (n : ℕ)

/-- Precompose the tuple of a homogeneous subgroup cochain with the retraction. -/
def pullback (c : (homogeneousCochains.{0, u, u} A).X n) :
    C(Fin (n + 1) → G, A) :=
  let z := resolutionTupleHomeomorph H A (n + 1) c.val
  ⟨fun a ↦ z (retract H hH ∘ a), z.continuous.comp
    (continuous_pi fun i ↦ (continuous_retract H hH).comp (continuous_apply i))⟩

/-- Equivariance for the subgroup is retained by pullback. -/
theorem pullback_equivariant (c : (homogeneousCochains.{0, u, u} A).X n)
    (h : H) (a : Fin (n + 1) → G) :
    pullback H hH A n c (fun i ↦ h.val * a i) = A.ρ h (pullback H hH A n c a) := by
  let z := resolutionTupleHomeomorph H A (n + 1) c.val
  change z (fun i ↦ retract H hH (h.val * a i)) = A.ρ h (z (retract H hH ∘ a))
  simp only [retract_mul]
  exact homogeneousCochain_tuple_equivariant H A n c h (retract H hH ∘ a)

/-- Pullback takes the cochain differential to alternating faces. -/
theorem pullback_d (c : (homogeneousCochains.{0, u, u} A).X n) (a : Fin (n + 2) → G) :
    Tuple.faces (pullback H hH A n c) a =
      pullback H hH A (n + 1) ((homogeneousCochains A).d n (n + 1) c) a := by
  rw [homogeneousCochains.d_eq]
  exact (resolutionTupleHomeomorph_d H A (n + 1) c.val (retract H hH ∘ a)).symm

/-- Extend a homogeneous cochain with values in the original module. -/
def extend (c : (homogeneousCochains.{0, u, u} A).X n) :
    (homogeneousCochains.{0, u, u} (subgroupCoinduced H A)).X n :=
  coinduce H A n (pullback H hH A n c) (pullback_equivariant H hH A n c)

/-- After evaluation at one, extension is ordinary pullback. -/
theorem evaluate_extend (c : (homogeneousCochains.{0, u, u} A).X n) :
    evaluate H A n (extend H hH A n c) = pullback H hH A n c :=
  evaluate_coinduce H A n _ _

/-- Restriction followed by coefficient evaluation retracts the extension. -/
theorem restrict_extend (c : (homogeneousCochains.{0, u, u} A).X n) :
    (cochainsMap.{0, u, u} (subtype H) (subgroupCoinducedEval H A)).f n
      (extend H hH A n c) = c := by
  apply Subtype.ext
  apply (resolutionTupleHomeomorph H A (n + 1)).injective
  apply ContinuousMap.ext
  intro a
  rw [evaluate_restriction, evaluate_extend]
  exact congrArg (resolutionTupleHomeomorph H A (n + 1) c.val)
    (funext fun i ↦ retract_val H hH (a i))

end ClosedShapiro

end ContinuousCohomology
