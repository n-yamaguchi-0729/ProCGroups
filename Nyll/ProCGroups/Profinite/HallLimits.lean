/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Profinite.HallTransfer
public import Nyll.ProCGroups.InverseSystems.FiniteStageFactorization

/-!
# Hall subgroups in surjective inverse systems

A finite quotient of the inverse limit factors through one of the finite
stages. Thus the Hall subgroup theorems need only hold on those stages.
-/

@[expose] public section

namespace ProCGroups

open InverseSystems ProC ProC.OpenNormalSubgroup

variable {I : Type*} [Preorder I] [Nonempty I] (S : InverseSystem (I := I))
  [∀ i, Group (S.X i)] [IsGroupSystem S] [∀ i, IsTopologicalGroup (S.X i)]
  [∀ i, Finite (S.X i)] [∀ i, DiscreteTopology (S.X i)]
  (hdir : Directed (· ≤ ·) (id : I → I))
  (hsurj : ∀ {i j : I} (hij : i ≤ j), Function.Surjective (S.map hij))

include hdir in
/-- Cofinality of the projection quotients among the finite quotients. -/
theorem exists_surjection_of_openNormalSubgroup (U : OpenNormalSubgroup S.inverseLimit) :
    ∃ i, ∃ f : S.X i →* S.inverseLimit ⧸ (U : Subgroup S.inverseLimit),
      Function.Surjective f ∧ f.comp (projectionHom S i) = (quotientProj U).toMonoidHom := by
  obtain ⟨i, f, _, he⟩ := S.factors_through_projection_finite_group_hom hdir
    (quotientProj U).toMonoidHom (quotientProj U).continuous
  refine ⟨i, f, ?_, MonoidHom.ext (fun x ↦ (congrFun he x).symm)⟩
  intro y
  obtain ⟨x, rfl⟩ := quotientProj_surjective U y
  exact ⟨S.projection i x, (congrFun he x).symm⟩

include hdir hsurj

/-- **Ribes–Zalesskii, Lemma 2.3.4(a).** The Hall condition on the
inverse limit is tested on the projections to every stage. -/
theorem isProfiniteHall_inverseLimit_iff {σ : Set ℕ} {H : Subgroup S.inverseLimit}
    (hc : IsClosed (H : Set S.inverseLimit)) :
    IsProfiniteHall σ H ↔ ∀ i, IsFiniteHall σ (H.map (projectionHom S i)) :=
  isProfiniteHall_iff_of_cofinal (Q := S.X)
    (fun i ↦ ⟨projectionHom S i, S.continuous_projection i⟩)
    (fun i ↦ S.surjective_π hdir hsurj i) (exists_surjection_of_openNormalSubgroup S hdir) hc

/-- **Ribes–Zalesskii, Theorem 2.3.5.** Hall existence, containment and
conjugacy pass from the finite stages to the inverse limit. -/
theorem hasProfiniteHallTheory_inverseLimit {σ : Set ℕ}
    (h : ∀ i, HasFiniteHallTheory σ (S.X i)) : HasProfiniteHallTheory σ S.inverseLimit :=
  hasProfiniteHallTheory_of_cofinal (Q := S.X)
    (fun i ↦ ⟨projectionHom S i, S.continuous_projection i⟩)
    (fun i ↦ S.surjective_π hdir hsurj i) (exists_surjection_of_openNormalSubgroup S hdir) h

end ProCGroups
