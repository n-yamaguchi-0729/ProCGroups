/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Profinite.Fusion
public import Nyll.ProCGroups.InverseSystems.ProjectionImageSystems

/-!
# Fusion in inverse systems

Closure in the sense of fusion is detected on the factors. This direction
requires neither surjectivity of the projections nor a Sylow hypothesis.
-/

@[expose] public section

namespace ProCGroups

open _root_.Subgroup InverseSystems

variable {I : Type*} [Preorder I] [Nonempty I]
  {X : InverseSystem (I := I)} [∀ i, Group (X.X i)] [IsGroupSystem X]
  [∀ i, CompactSpace (X.X i)] [∀ i, T2Space (X.X i)]
  {W S : Subgroup X.inverseLimit}

private theorem le_of_projections (hd : Directed (· ≤ ·) (id : I → I))
    (hs : IsClosed (S : Set X.inverseLimit))
    (h : ∀ i, W.map (projectionHom X i) ≤ S.map (projectionHom X i)) : W ≤ S := by
  intro x hx
  exact (InverseSystem.mem_isClosed_iff_forall_projection_mem hd hs).mpr
    fun i ↦ h i (mem_map_of_mem _ hx)

/-- **Ribes–Zalesskii, Exercise 2.3.14(b).** Weak closure is preserved
under inverse limits of compact Hausdorff groups. -/
theorem isWeaklyClosedIn_of_projections [∀ i, IsTopologicalGroup (X.X i)]
    (hd : Directed (· ≤ ·) (id : I → I)) (hw : IsClosed (W : Set X.inverseLimit))
    (hs : IsClosed (S : Set X.inverseLimit))
    (h : ∀ i, IsWeaklyClosedIn (W.map (projectionHom X i)) (S.map (projectionHom X i))) :
    IsWeaklyClosedIn W S := by
  refine ⟨le_of_projections hd hs (fun i ↦ (h i).1), fun g hg ↦ ?_⟩
  have hc : IsClosed (W.map (MulAut.conj g).toMonoidHom : Set X.inverseLimit) :=
    (hw.isCompact.image (IsTopologicalGroup.continuous_conj g)).isClosed
  have he (i : I) :
      (W.map (MulAut.conj g).toMonoidHom).map (projectionHom X i) =
        W.map (projectionHom X i) := by
    rw [map_conjugate]
    exact (h i).2 _ ((map_conjugate _ _ _).ge.trans (map_mono hg))
  exact le_antisymm (le_of_projections hd hw (fun i ↦ (he i).le))
    (le_of_projections hd hc (fun i ↦ (he i).ge))

/-- **Ribes–Zalesskii, Exercise 2.3.14(b).** Strong closure is preserved
under inverse limits. -/
theorem isStronglyClosedIn_of_projections
    (hd : Directed (· ≤ ·) (id : I → I)) (hw : IsClosed (W : Set X.inverseLimit))
    (hs : IsClosed (S : Set X.inverseLimit))
    (h : ∀ i, IsStronglyClosedIn (W.map (projectionHom X i)) (S.map (projectionHom X i))) :
    IsStronglyClosedIn W S := by
  refine ⟨le_of_projections hd hs (fun i ↦ (h i).1), fun g ↦ le_of_projections hd hw ?_⟩
  intro i
  exact le_trans (le_inf ((map_mono inf_le_left).trans (map_conjugate W g _).le)
    (map_mono inf_le_right)) ((h i).2 _)

end ProCGroups
