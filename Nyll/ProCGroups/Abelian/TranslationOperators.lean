/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Topology.Algebra.Algebra

/-!
# Translation operators on a compact abelian group

The bicommutant of the translations is a closed commutative operator algebra.
It contains the translations, and will contain convolution by each continuous
function. The translations act continuously on each fixed vector.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.Duality.CompactCharacters

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Translation on complex-valued continuous functions with the uniform norm. -/
def translation (g : G) : C(G, ℂ) →L[ℂ] C(G, ℂ) :=
  ContinuousMap.compCLM ℂ ℂ ⟨fun x ↦ g * x, continuous_const.mul continuous_id⟩

/-- Value of a translated continuous function. -/
theorem translation_apply (g : G) (v : C(G, ℂ)) (x : G) : translation g v x = v (g * x) := rfl

/-- The action of the identity. -/
theorem translation_one : translation (1 : G) = 1 := by
  apply ContinuousLinearMap.ext
  intro v
  exact ContinuousMap.ext fun x ↦ congrArg v (one_mul x)

/-- Multiplication in the group acts by composition of translations. -/
theorem translation_mul (g h : G) : translation (g * h) = translation g * translation h := by
  apply ContinuousLinearMap.ext
  intro v
  exact ContinuousMap.ext fun x ↦ congrArg v
    ((congrArg (· * x) (mul_comm g h)).trans (mul_assoc h g x))

/-- Each translated orbit is continuous for the uniform norm. -/
theorem continuous_translation (v : C(G, ℂ)) : Continuous (fun g ↦ translation g v) :=
  ContinuousMap.continuous_of_continuous_uncurry _ (v.continuous.comp continuous_mul)

variable [CompactSpace G]

/-- Translations are contractions in the uniform norm. -/
theorem norm_translation_le (g : G) : ‖translation g‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg _)]
  exact fun x ↦ v.norm_coe_le_norm (g * x)

/-- The bicommutant of all translations. -/
def operatorAlgebra (G : Type*) [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] : Subalgebra ℂ (C(G, ℂ) →L[ℂ] C(G, ℂ)) :=
  Subalgebra.centralizer ℂ (Set.range (translation (G := G))).centralizer

instance : CompleteSpace (operatorAlgebra G) := by
  have : IsClosed (operatorAlgebra G : Set (C(G, ℂ) →L[ℂ] C(G, ℂ))) :=
    Set.isClosed_centralizer (Set.range (translation (G := G))).centralizer
  exact IsClosed.completeSpace_coe

/-- The bicommutant is commutative since all the translations commute. -/
theorem operatorAlgebra_comm (a b : operatorAlgebra G) : a * b = b * a := by
  have h : Set.range (translation (G := G)) ⊆ (Set.range (translation (G := G))).centralizer := by
    rintro _ ⟨g, rfl⟩
    apply Set.mem_centralizer_iff.mpr
    rintro _ ⟨x, rfl⟩
    rw [← translation_mul, mul_comm, translation_mul]
  exact Subtype.ext ((Subalgebra.mem_centralizer_iff ℂ).mp b.property a.val
    (Set.centralizer_subset h a.property))

/-- Translation as an element of its bicommutant. -/
def translate : G →* operatorAlgebra G where
  toFun g := ⟨translation g, Set.subset_centralizer_centralizer
    (S := Set.range (translation (G := G))) ⟨g, rfl⟩⟩
  map_one' := Subtype.ext translation_one
  map_mul' g h := Subtype.ext (translation_mul g h)

end ProCGroups.Duality.CompactCharacters
