/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Completion.ContinuousToProC
public import Nyll.ProCGroups.FreeProC.Basic
public import Nyll.ProCGroups.ProC.Quotients.ClosedNormal

/-!
# A free pro-C group on a topological space with a specified set of basepoints

First complete the abstract free group. Impose continuity on the original
generating space and send a given subset to one by dividing out the common
kernel of all evaluations satisfying these requirements. The quotient lives
in the universe of the source, even though the family of evaluations is large.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.FreeProC.Space

open Completion FiniteGroupClass Generation ProC

universe u

variable {C : FiniteGroupClass.{u}} (hC : C.Formation)
    {X : Type u} [TopologicalSpace X] (S : Set X)

/-- An evaluation on the completed abstract free group whose restriction
to the generating space is continuous and sends `S` to one. -/
structure Evaluation where
  /-- A profinite target. -/
  target : ProfiniteGrp.{u}
  /-- The evaluating homomorphism. -/
  eval : proCCompletion C hC (FreeGroup X) →ₜ* target
  /-- Continuity on the original space of letters. -/
  continuous : Continuous (fun x : X ↦ eval (canonicalHom hC (FreeGroup X) (FreeGroup.of x)))
  /-- The prescribed relations at the basepoints. -/
  map_one : ∀ x ∈ S, eval (canonicalHom hC (FreeGroup X) (FreeGroup.of x)) = 1

/-- The joint evaluation map. Its kernel is a closed normal subgroup. -/
def evaluationMap :
    proCCompletion C hC (FreeGroup X) →ₜ* ∀ t : Evaluation hC S, t.target where
  toMonoidHom := MonoidHom.pi fun t ↦ t.eval.toMonoidHom
  continuous_toFun := continuous_pi fun t ↦ t.eval.continuous

/-- The pro-\(C\) group obtained by imposing the continuity and
basepoint conditions on the abstract generating family. -/
def groupOn : ProCGrp C := by
  let P := proCCompletion C hC (FreeGroup X)
  let K := (evaluationMap hC S).toMonoidHom.ker
  have hc : IsClosed (K : Set P) := ContinuousMonoidHom.isClosed_ker _
  have := totallyDisconnectedSpace_quotient_closedNormal K hc
  exact ProCGrp.of C (ProfiniteGrp.of (P ⧸ K)) <|
    HasOpenNormalBasisInClass.of_surjective hC P.property
      (ContinuousMonoidHom.quotientMk K) (QuotientGroup.mk'_surjective K)

/-- The canonical projection from the completion of the abstract free group. -/
def projection : proCCompletion C hC (FreeGroup X) →ₜ* groupOn hC S :=
  ContinuousMonoidHom.quotientMk (evaluationMap hC S).toMonoidHom.ker

/-- The canonical generating map. -/
def generator (x : X) : groupOn hC S :=
  projection hC S (canonicalHom hC (FreeGroup X) (FreeGroup.of x))

/-- The prescribed basepoints are killed. -/
theorem generator_eq_one {x : X} (hx : x ∈ S) : generator hC S x = 1 := by
  apply (QuotientGroup.eq_one_iff (N := (evaluationMap hC S).toMonoidHom.ker) _).mpr
  exact funext fun t ↦ t.map_one x hx

/-- Continuity on the generating space follows from the compact
embedding of the quotient into the product of all evaluations. -/
theorem continuous_generator : Continuous (generator hC S) := by
  let p := evaluationMap hC S
  let j := QuotientGroup.kerLift p.toMonoidHom
  have hj : Continuous j :=
    (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr p.continuous
  apply (hj.isClosedEmbedding (QuotientGroup.kerLift_injective _)).isInducing.continuous_iff.mpr
  exact continuous_pi fun t ↦ t.continuous

/-- Every evaluation factors through the projection. -/
def descend (t : Evaluation hC S) : groupOn hC S →ₜ* t.target :=
  QuotientGroup.liftₜ (evaluationMap hC S).toMonoidHom.ker t.eval
    (fun _ hx ↦ congrFun (MonoidHom.mem_ker.mp hx) t)

/-- Evaluating the descended homomorphism on a generator. -/
theorem descend_generator (t : Evaluation hC S) (x : X) :
    descend hC S t (generator hC S x) =
      t.eval (canonicalHom hC (FreeGroup X) (FreeGroup.of x)) := rfl

end ProCGroups.FreeProC.Space
