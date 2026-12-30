/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.Basic

/-!
# Equivalences of free groups on convergent bases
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

variable {Y : Type u}
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    {κ : Y → G} (hκ : IsEpimorphicallyFreeProCGroupOnConvergingSet (C := C) Y G κ)

/-- The convergent generating family underlying a basis. -/
def generatingMap : ConvergingGeneratingMap X F :=
  ⟨ι, hι.convergesToOneAlongOpenSubgroups, hι.generates_range⟩

/-- A bijection of bases induces a continuous homomorphism. -/
def compareBases (e : X ≃ Y) : F →ₜ* G :=
  hι.liftConvergingGeneratingMap hκ.hasOpenNormalBasisInClass (hκ.generatingMap.reindex e)

/-- The induced homomorphism on each basis element. -/
@[simp]
theorem compareBases_apply (e : X ≃ Y) (x : X) :
    hι.compareBases hκ e (ι x) = κ (e x) :=
  hι.liftConvergingGeneratingMap_apply _ _ x

/-- A permutation of bases and its inverse give inverse continuous maps. -/
theorem compareBases_leftInverse (e : X ≃ Y) :
    Function.LeftInverse (hκ.compareBases hι e.symm) (hι.compareBases hκ e) := by
  have he : (hκ.compareBases hι e.symm).comp (hι.compareBases hκ e) =
      ContinuousMonoidHom.id F := by
    apply hι.hom_ext
    intro x
    rw [ContinuousMonoidHom.comp_toFun, compareBases_apply, compareBases_apply,
      Equiv.symm_apply_apply]
    rfl
  exact fun y ↦ DFunLike.congr_fun he y

/-- Any bijection of convergent bases extends to a continuous group
isomorphism. The sets need not be finite. -/
def basisEquiv (e : X ≃ Y) : F ≃ₜ* G where
  toFun := hι.compareBases hκ e
  invFun := hκ.compareBases hι e.symm
  left_inv := hι.compareBases_leftInverse hκ e
  right_inv := hκ.compareBases_leftInverse hι e.symm
  map_mul' := map_mul _
  continuous_toFun := (hι.compareBases hκ e).continuous
  continuous_invFun := (hκ.compareBases hι e.symm).continuous

/-- The resulting isomorphism extends the original bijection. -/
@[simp]
theorem basisEquiv_apply (e : X ≃ Y) (x : X) :
    hι.basisEquiv hκ e (ι x) = κ (e x) := hι.compareBases_apply hκ e x

include hι in
/-- Reindexing a basis by a bijection preserves its universal property. -/
theorem reindex (e : Y ≃ X) :
    IsEpimorphicallyFreeProCGroupOnConvergingSet (C := C) Y F (ι ∘ e) := by
  let f := hι.generatingMap.reindex e
  refine ⟨hι.hasOpenNormalBasisInClass, f.convergesToOneAlongOpenSubgroups, f.generates, ?_⟩
  intro P _ _ _ _ _ _ hp φ hc hg
  let ψ := (⟨φ, hc, hg⟩ : ConvergingGeneratingMap Y P).reindex e.symm
  obtain ⟨g, ⟨hg, he⟩, hu⟩ := hι.existsUnique_lift hp ψ ψ.convergesToOneAlongOpenSubgroups
    ψ.generates
  refine ⟨g, ⟨hg, fun y ↦ (he (e y)).trans (congrArg φ (e.symm_apply_apply y))⟩, ?_⟩
  rintro g' ⟨hg', he'⟩
  apply hu g'
  refine ⟨hg', ?_⟩
  intro x
  exact (congrArg (g' ∘ ι) (e.apply_symm_apply x).symm).trans (he' (e.symm x))

end ProCGroups.FreeProC.IsEpimorphicallyFreeProCGroupOnConvergingSet
