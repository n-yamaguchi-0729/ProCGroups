/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.Converging.FiniteLimit
public import Nyll.ProCGroups.ProC.OpenNormalSubgroups.Basic

/-!
# Finite projections preserving the index of an open subgroup

The kernel bound for the normal core of an open subgroup determines a
cofinal subsystem in which all projections preserve its index.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.FreeProC.IsEpimorphicallyFreeProCGroupOnConvergingSet

open FiniteGroupClass Generation ProC

universe u

variable {C : FiniteGroupClass.{u}} {X : Type u}
    {F : Type u} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    {ι : X → F} (hι : IsEpimorphicallyFreeProCGroupOnConvergingSet (C := C) X F ι)

open InverseSystems

variable (hC : C.Formation)

/-- The free group can be recovered using only finite alphabets
containing the prescribed finite subset. -/
def finiteLimitEquivAbove (s : Finset X) :
    F ≃ₜ* ((finiteBasisSystem hC X).restrict (Set.Ici s)).inverseLimit := by
  classical
  exact (hι.finiteLimitEquiv hC).trans
    ((finiteBasisSystem hC X).continuousMulEquiv_restrict_cofinal (Set.Ici s)
      (fun a b ↦ ⟨a ⊔ b, le_sup_left, le_sup_right⟩)
      (fun t ↦ ⟨⟨s ⊔ t, show s ≤ s ⊔ t from le_sup_left⟩, show t ≤ s ⊔ t from le_sup_right⟩))

/-- A coordinate of the restricted limit is the original finite projection. -/
@[simp]
theorem projection_finiteLimitEquivAbove (s : Finset X) (t : Set.Ici s) (x : F) :
    ((finiteBasisSystem hC X).restrict (Set.Ici s)).projection t
      (hι.finiteLimitEquivAbove hC s x) = hι.finiteProjection hC t.val x :=
  rfl

/-- **Ribes–Zalesskii, Proposition 3.3.12.** Above some finite alphabet
the projections preserve the index of `H` and recover `H` by pullback.
These are the coordinates of `finiteLimitEquivAbove`. -/
theorem exists_index_preserving_finiteProjections (H : OpenSubgroup F) :
    ∃ s : Finset X, ∀ t : Set.Ici s,
      let p := (hι.finiteProjection hC t.val).toMonoidHom
      (H.toSubgroup.map p).comap p = H.toSubgroup ∧
        (H.toSubgroup.map p).index = H.toSubgroup.index := by
  obtain ⟨s, hs⟩ := hι.exists_finiteProjection_ker_le hC (OpenNormalSubgroup.normalCore H)
  refine ⟨s, ?_⟩
  intro t p
  have hk : p.ker ≤ H.toSubgroup :=
    (hs t.val t.property).trans (OpenNormalSubgroup.normalCore_le H)
  have he := Subgroup.comap_map_eq_self hk
  refine ⟨he, ?_⟩
  rw [← Subgroup.index_comap_of_surjective _ (f := p) (hι.finiteProjection_surjective hC t.val),
    he]

end ProCGroups.FreeProC.IsEpimorphicallyFreeProCGroupOnConvergingSet
