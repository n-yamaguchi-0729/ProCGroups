/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.GroupTheory.Coprod.Basic
public import Mathlib.GroupTheory.SemidirectProduct
public import Nyll.ProCGroups.Completion.Closure
public import Nyll.ProCGroups.Completion.Map

/-!
# Pro-C topologies on retracts, semidirect factors and free factors
-/

@[expose] public section

namespace ProCGroups.Completion

open FiniteGroupClass Topology

universe u

variable {C : FiniteGroupClass.{u}} (hV : C.Variety) {G H : Type u} [Group G] [Group H]

/-- The pro-\(C\) topology restricts to the full topology on any
retract. In a residually \(C\) group the retract is also closed. -/
theorem embedding_of_leftInverse (i : H →* G) (r : G →* H) (hr : Function.LeftInverse r i) :
    let hC := variety_formation hV C.isomClosed
    letI := proCTopology hC G
    letI := proCTopology hC H
    IsEmbedding i ∧ (hC.quotients.IsResiduallyC (G := G) → IsClosed (Set.range i)) := by
  let hC := variety_formation hV C.isomClosed
  let := proCTopology hC G
  let := proCTopology hC H
  have hi := continuous_of_variety hC hV i
  have hr' := continuous_of_variety hC hV r
  refine ⟨hr.isEmbedding hr' hi, fun h ↦ ?_⟩
  have := (t2Space_proCTopology_iff hC G).mpr h
  exact hr.isClosed_range hr' hi

/-- **Ribes–Zalesskii, Lemma 3.1.5.** The acting factor of a
semidirect product carries its full topology and is closed if the
semidirect product is residually \(C\). -/
theorem semidirectProduct_embedding (φ : H →* MulAut G) :
    let hC := variety_formation hV C.isomClosed
    letI := proCTopology hC (G ⋊[φ] H)
    letI := proCTopology hC H
    let i : H →* G ⋊[φ] H := SemidirectProduct.inr
    IsEmbedding i ∧
      (hC.quotients.IsResiduallyC (G := G ⋊[φ] H) → IsClosed (Set.range i)) :=
  embedding_of_leftInverse hV SemidirectProduct.inr SemidirectProduct.rightHom
    SemidirectProduct.rightHom_inr

/-- **Ribes–Zalesskii, Corollary 3.1.6.** A free factor carries its
full topology and is closed in a residually \(C\) free product. -/
theorem freeProduct_embedding (G H : Type u) [Group G] [Group H] :
    let hC := variety_formation hV C.isomClosed
    letI := proCTopology hC (Monoid.Coprod G H)
    letI := proCTopology hC H
    let i : H →* Monoid.Coprod G H := Monoid.Coprod.inr
    IsEmbedding i ∧
      (hC.quotients.IsResiduallyC (G := Monoid.Coprod G H) → IsClosed (Set.range i)) :=
  embedding_of_leftInverse hV (Monoid.Coprod.inr : H →* Monoid.Coprod G H)
    Monoid.Coprod.snd Monoid.Coprod.snd_apply_inr

/-- A splitting of abstract homomorphisms remains a splitting after
completion. -/
theorem leftInverse_completionMap (i : H →* G) (r : G →* H) (hr : Function.LeftInverse r i) :
    let hC := variety_formation hV C.isomClosed
    Function.LeftInverse (completionMap hC r (continuous_of_variety hC hV r))
      (completionMap hC i (continuous_of_variety hC hV i)) := by
  let hC := variety_formation hV C.isomClosed
  let F := completionMap hC r (continuous_of_variety hC hV r)
  let I := completionMap hC i (continuous_of_variety hC hV i)
  have he : F.comp I = ContinuousMonoidHom.id _ := by
    apply hom_ext hC
    intro x
    change completionMap hC r _ (completionMap hC i _ (canonicalHom hC H x)) = canonicalHom hC H x
    rw [completionMap_apply, completionMap_apply, hr x]
  exact fun x ↦ DFunLike.congr_fun he x

end ProCGroups.Completion
