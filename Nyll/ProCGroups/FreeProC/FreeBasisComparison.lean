/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.Basic
public import Nyll.ProCGroups.Topologies.QuotientMaps

/-! # Comparing free profinite groups by their finite bases -/

public section

open ProCGroups.ProC

namespace ProCGroups.FreeProC

universe u v w

private theorem generates_range_comp_equiv {A : Type v} {B : Type w} {T : Type u}
    [Group T] [TopologicalSpace T] [IsTopologicalGroup T]
    (f : A → T) (h : Generation.TopologicallyGenerates (Set.range f)) (a : B ≃ A) :
    Generation.TopologicallyGenerates (Set.range (f ∘ a)) := by
  have heq : Set.range (f ∘ a) = Set.range f := by
    ext x
    constructor
    · rintro ⟨b, rfl⟩
      exact ⟨a b, rfl⟩
    · rintro ⟨b, rfl⟩
      exact ⟨a.symm b, congrArg f (a.apply_symm_apply b)⟩
  exact heq.symm ▸ h

/-- A bijection between two finite free bases lifts to an isomorphism of
the profinite groups with those bases. -/
theorem exists_freeProCEquiv_of_finite_basisEquiv
    {C : FiniteGroupClass.{u}} {I : Type v} {J : Type w} [Finite I] [Finite J]
    {P Q : Type u}
    [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P] [T2Space P]
    [TotallyDisconnectedSpace P]
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q]
    [TotallyDisconnectedSpace Q]
    {i : I → P} {j : J → Q}
    (hi : IsEpimorphicallyFreeProCGroupOnConvergingSet (C := C) I P i)
    (hj : IsEpimorphicallyFreeProCGroupOnConvergingSet (C := C) J Q j) (e : I ≃ J) :
    ∃ E : P ≃ₜ* Q, ∀ a : I, E (i a) = j (e a) := by
  obtain ⟨f, hf, -⟩ := hi.existsUnique_lift hj.hasOpenNormalBasisInClass (j ∘ e)
    (FamilyConvergesToOneAlongOpenSubgroups.of_finite_domain _)
    (generates_range_comp_equiv j hj.generates_range e)
  obtain ⟨g, hg, -⟩ := hj.existsUnique_lift hi.hasOpenNormalBasisInClass (i ∘ e.symm)
    (FamilyConvergesToOneAlongOpenSubgroups.of_finite_domain _)
    (generates_range_comp_equiv i hi.generates_range e.symm)
  let f' : P →ₜ* Q := ⟨f, hf.1⟩
  let g' : Q →ₜ* P := ⟨g, hg.1⟩
  have hgf : g'.comp f' = ContinuousMonoidHom.id P := by
    apply Generation.continuousMonoidHom_ext_of_topologicallyGenerates hi.generates_range
    rintro _ ⟨a, rfl⟩
    change g (f (i a)) = i a
    exact (congrArg g (hf.2 a)).trans ((hg.2 (e a)).trans
      (congrArg i (e.symm_apply_apply a)))
  have hfg : f'.comp g' = ContinuousMonoidHom.id Q := by
    apply Generation.continuousMonoidHom_ext_of_topologicallyGenerates hj.generates_range
    rintro _ ⟨a, rfl⟩
    change f (g (j a)) = j a
    exact (congrArg f (hg.2 a)).trans ((hf.2 (e.symm a)).trans
      (congrArg j (e.apply_symm_apply a)))
  exact ⟨ContinuousMulEquiv.ofHomInv f' g'
    (fun a => DFunLike.congr_fun hgf a) (fun a => DFunLike.congr_fun hfg a), hf.2⟩

end ProCGroups.FreeProC
