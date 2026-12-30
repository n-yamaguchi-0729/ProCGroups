/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.ProC.Quotients.EquivariantRetraction
public import Nyll.GaloisCohomology.ClosedShapiro.PrismIdentity
public import Nyll.GaloisCohomology.ClosedShapiro.PrismContinuity
public import Nyll.GaloisCohomology.ClosedShapiro.PrismEquivariance
public import Nyll.GaloisCohomology.ClosedShapiro.CochainEvaluation

/-!
# The prism of a coset retraction

Apply the prism to the retraction followed by inclusion and to the
identity. Equivariance under the subgroup follows from equivariance
of the retraction. Its boundary is the discrepancy between the
original cocycle and the pullback of its restriction.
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

/-- The retraction viewed as a self-map of the group. -/
def project (g : G) : G := (retract H hH g).val

/-- The projection commutes with left translation by a subgroup element. -/
theorem project_mul (h : H) (g : G) : project H hH (h.val * g) = h.val * project H hH g :=
  congrArg Subtype.val (retract_mul H hH h g)

variable (n : ℕ) (z : C(Fin (n + 2) → G, A))

/-- The continuous correction to the pulled-back subgroup primitive. -/
def correction : C(Fin (n + 1) → G, A) :=
  ⟨Tuple.prism (project H hH) id z, Tuple.continuous_prism
    (continuous_subtypeVal.comp (continuous_retract H hH)) continuous_id z.continuous⟩

/-- The correction preserves subgroup equivariance. -/
theorem correction_equivariant
    (hz : ∀ (h : H) (a : Fin (n + 2) → G), z (fun i ↦ h.val * a i) = A.ρ h (z a))
    (h : H) (a : Fin (n + 1) → G) :
    correction H hH A n z (fun i ↦ h.val * a i) = A.ρ h (correction H hH A n z a) :=
  Tuple.prism_translate (project H hH) id (fun g ↦ h.val * g) (fun g ↦ h.val * g)
    (A.ρ h).toLinearMap.toAddMonoidHom (fun g ↦ (project_mul H hH h g).symm)
    (fun _ ↦ rfl) z z (hz h) a

/-- The differential of the correction is the pullback difference. -/
theorem correction_faces (hz : Tuple.faces z = 0) (a : Fin (n + 2) → G) :
    Tuple.faces (correction H hH A n z) a = z a - z (project H hH ∘ a) :=
  Tuple.faces_prism_of_closed (project H hH) id z hz a

end ClosedShapiro

end ContinuousCohomology
