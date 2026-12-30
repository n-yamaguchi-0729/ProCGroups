/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Completion.Map
public import Nyll.ProCGroups.FreeProC.Converging.BasisEquiv
public import Nyll.ProCGroups.FreeProC.Pointed.OnePoint

/-!
# Free groups of finite rank and their pro-C completions

For a formation, lifting only generating tuples avoids requiring
subgroup closure of the class of finite groups.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.FreeProC

open Completion FiniteGroupClass Generation

universe u

variable {C : FiniteGroupClass.{u}} (hC : C.Formation) (X : Type u) [Finite X]

/-- **Ribes–Zalesskii, Proposition 3.3.6.** The actual completion of
the finite-rank abstract free group is free on its canonical generators
for any formation. -/
theorem freeGroupCompletion_isFree :
    IsEpimorphicallyFreeProCGroupOnConvergingSet (C := C) X
      (proCCompletion C hC (FreeGroup X)) (canonicalHom hC (FreeGroup X) ∘ FreeGroup.of) := by
  let η := canonicalHom hC (FreeGroup X)
  refine ⟨(proCCompletion C hC (FreeGroup X)).property,
    FamilyConvergesToOneAlongOpenSubgroups.of_finite_domain _, ?_, ?_⟩
  · rw [topologicallyGenerates_iff_dense, Set.range_comp, ← MonoidHom.map_closure,
      FreeGroup.closure_range_of, Subgroup.map_top]
    exact denseRange_canonicalHom hC _
  intro G _ _ _ _ _ _ hG φ _ hg
  rw [topologicallyGenerates_iff_dense, ← FreeGroup.range_lift_eq_closure] at hg
  have hc := continuous_to_proC_of_denseRange hC hG (f := FreeGroup.lift φ) hg
  let f := extend hC hG (FreeGroup.lift φ) hc
  have he (x : X) : f (η (FreeGroup.of x)) = φ x :=
    (extend_apply hC hG _ hc _).trans FreeGroup.lift_apply_of
  refine ⟨f.toMonoidHom, ⟨f.continuous, he⟩, ?_⟩
  rintro g ⟨hg, hg'⟩
  have heq : g.comp η = f.toMonoidHom.comp η :=
    FreeGroup.ext_hom _ _ fun x ↦ (hg' x).trans (he x).symm
  have h : (⟨g, hg⟩ : proCCompletion C hC (FreeGroup X) →ₜ* G) = f :=
    Completion.hom_ext hC (fun y ↦ DFunLike.congr_fun heq y)
  exact congrArg ContinuousMonoidHom.toMonoidHom h

/-- The canonical isomorphism between the two constructions at finite rank. -/
def completionEquivFreeOnSet :
    proCCompletion C hC (FreeGroup X) ≃ₜ* freeOnSet hC X :=
  (freeGroupCompletion_isFree hC X).basisEquiv (freeOnSet_isFree hC X) (Equiv.refl X)

/-- The free letters correspond under the isomorphism. -/
@[simp]
theorem completionEquivFreeOnSet_apply (x : X) :
    completionEquivFreeOnSet hC X (canonicalHom hC (FreeGroup X) (FreeGroup.of x)) =
      setGenerator hC X x :=
  (freeGroupCompletion_isFree hC X).basisEquiv_apply (freeOnSet_isFree hC X) (Equiv.refl X) x

end ProCGroups.FreeProC
