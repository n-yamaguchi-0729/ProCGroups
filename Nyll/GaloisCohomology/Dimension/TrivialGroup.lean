/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.Dimension.KernelAndCokernel
public import Nyll.GaloisCohomology.Topology.ContinuousCoinducedPrimitives
public import Nyll.GaloisCohomology.Topology.ContinuousRepresentationUniverseLift

/-!
# Positive-degree cohomology of a trivial group

Evaluation at one is equivariant for a trivial group and splits the
constant-map inclusion into the acyclic coinduced module.
-/

@[expose] public section

noncomputable section
universe u
open CategoryTheory TopRep AddCommGroup

namespace ContinuousCohomology

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

attribute [local instance] TopRep.integralModuleOfRepresentation

variable [Subsingleton G] (A : TopRep.{u} ℤ G)

/-- Evaluation of a function on a trivial group at its unique element. -/
def trivialGroupEvaluation : A.coind₁ ⟶ A := by
  let : Module ℤ A := A.hV2
  let : Module ℤ A.coind₁ := A.coind₁.hV2
  let e : ContIntertwiningMap A.coind₁.ρ A.ρ :=
    { toFun := fun f ↦ f 1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := continuous_eval_const 1
      isIntertwining' := fun g ↦ by
        rw [Subsingleton.elim g 1, map_one, map_one]
        rfl }
  exact ConcreteCategory.ofHom (C := TopRep ℤ G) e

/-- Positive-degree continuous cohomology of a trivial group vanishes. -/
theorem eq_zero_of_subsingleton_group [LocallyCompactSpace G]
    (n : ℕ) (x : continuousCohomology (n + 1) A) : x = 0 := by
  let j : A ⟶ A.coind₁ := (TopRep.coind₁ι (k := ℤ) (G := G)).app A
  have he : j ≫ trivialGroupEvaluation A = 𝟙 A := by
    apply ConcreteCategory.hom_ext
    intro a
    rfl
  have hm := map_coefficient_comp_apply j (trivialGroupEvaluation A) (n + 1) x
  have hu := congrArg (fun f : A ⟶ A ↦ map (ContinuousMonoidHom.id G) f (n + 1) x) he
  have hi := ConcreteCategory.congr_hom (map_id A (n + 1)) x
  have hz := (hu.trans hi).symm.trans hm
  have h := continuousCohomology_coinduced_eq_zero G A n
    (map (ContinuousMonoidHom.id G) j (n + 1) x)
  rw [h, map_zero] at hz
  exact hz

end ContinuousCohomology
