/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.Topology.InvariantCoefficientSubrepresentation
public import Nyll.GaloisCohomology.Topology.ContinuousRepresentationUniverseLift
public import Nyll.ProCGroups.Topologies.ContinuousMonoidHom

/-!
# Quotient representations on fixed vectors

If `N` is normal, the `N`-fixed vectors form a subrepresentation on
which the action factors through the quotient. The inclusion is the
coefficient morphism used in inflation (Ribes–Zalesskii, §6.5).
-/

@[expose] public section

open CategoryTheory ContRepresentation
open ProCGroups.ContinuousMonoidHom (quotientMk)

noncomputable section

namespace TopRep

universe u

attribute [local instance] TopRep.integralModuleOfRepresentation

variable {G : Type u} [Group G] [TopologicalSpace G]
variable (A : TopRep.{u} ℤ G)
variable (N : Subgroup G) [N.Normal]

/-- The fixed submodule for the restricted action. -/
abbrev subgroupFixed : Submodule ℤ A := (A.ρ.restrict N.subtype).invariants

omit [TopologicalSpace G] in
/-- Normality makes the fixed submodule stable under the whole group. -/
theorem subgroupFixed_stable (g : G) :
    subgroupFixed A N ≤ (subgroupFixed A N).comap (A.ρ g).toLinearMap := by
  intro a ha n
  change A.ρ n.val (A.ρ g a) = A.ρ g a
  let d : N := ⟨g⁻¹ * n.val * g, Subgroup.Normal.conj_mem' inferInstance n.val n.property g⟩
  have hd : A.ρ d.val a = a := ha d
  have he : g * d.val = n.val * g := by
    change g * (g⁻¹ * n.val * g) = n.val * g
    rw [← mul_assoc, mul_inv_cancel_left]
  calc
    _ = A.ρ (n.val * g) a := congrArg (fun f : A →L[ℤ] A ↦ f a) (map_mul A.ρ n.val g).symm
    _ = A.ρ g (A.ρ d.val a) := by
      rw [← he, map_mul]
      rfl
    _ = _ := congrArg (A.ρ g) hd

/-- The quotient group acts on the actual fixed submodule. -/
def quotientInvariants : TopRep.{u} ℤ (G ⧸ N) := by
  let W := subgroupFixed A N
  let B := invariantSubmoduleTopRep ℤ G A W (subgroupFixed_stable A N)
  have h : N ≤ B.ρ.toMonoidHom.ker := by
    intro g hg
    apply ContinuousLinearMap.ext
    intro b
    exact Subtype.ext (b.property (⟨g, hg⟩ : N))
  exact TopRep.of (X := B)
    (ContRepresentation.ofMonoidHom (QuotientGroup.lift N B.ρ.toMonoidHom h))

/-- The quotient action on representatives is the original action. -/
theorem quotientInvariants_mk (g : G) (a : quotientInvariants A N) :
    ((quotientInvariants A N).ρ (quotientMk N g) a).val = A.ρ g a.val := rfl

/-- The fixed representation inherits discreteness. -/
instance quotientInvariants_discrete [DiscreteTopology A] :
    DiscreteTopology (quotientInvariants A N) :=
  inferInstanceAs (DiscreteTopology (subgroupFixed A N))

/-- The coefficient inclusion in the inflation map. -/
def quotientInvariantsInclusion :
    res (quotientMk N).toMonoidHom (quotientInvariants A N) ⟶ A :=
  invariantSubmoduleInclusion ℤ G A (subgroupFixed A N) (subgroupFixed_stable A N)

/-- Inflation includes the underlying fixed vector. -/
theorem quotientInvariantsInclusion_apply (a : quotientInvariants A N) :
    quotientInvariantsInclusion A N a = a.val := rfl

end TopRep
