/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.Pointed.Separation
public import Nyll.ProCGroups.FreeProC.Converging.BasisEquiv
public import Nyll.ProCGroups.FreeProC.Converging.ExtensionByOne

/-!
# Nontrivial convergent bases and finite generating sets
-/

@[expose] public section

namespace ProCGroups.FreeProC.IsEpimorphicallyFreeProCGroupOnConvergingSet

open FiniteGroupClass Generation ProC

universe u

variable {C : FiniteGroupClass.{u}} {X : Type u}
    {F : Type u} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    {ι : X → F} (hι : IsEpimorphicallyFreeProCGroupOnConvergingSet (C := C) X F ι)

open FiniteGeneration

include hι

/-- The pointed basis on the one-point compactification of a discrete index set. -/
theorem onePoint [TopologicalSpace X] [DiscreteTopology X] :
    IsEpimorphicallyPointedFreeProCGroupOn (C := C) (OnePoint X) OnePoint.infty F
      (OnePoint.rec (C := fun _ ↦ F) 1 ι) :=
  (pointed_iff_converging rfl).mpr hι

/-- In a nontrivial free group a converging basis is injective and
omits the identity, even when the formation has no cyclic test group. -/
theorem injective_and_ne_one (hC : C.Formation) [Nontrivial F] :
    Function.Injective ι ∧ ∀ x, ι x ≠ 1 := by
  let : TopologicalSpace X := ⊥
  have : DiscreteTopology X := ⟨rfl⟩
  have hi := hι.onePoint.injective hC
  exact ⟨fun _ _ he ↦ OnePoint.coe_injective (hi he),
    fun x he ↦ OnePoint.coe_ne_infty x (hi he)⟩

/-- A basis element cannot be omitted from the support of a generating
tuple of a finitely generated free group. -/
theorem surjective_of_generating_embedding (hC : C.Formation) [Nontrivial F]
    (hfg : TopologicallyFinitelyGenerated F)
    {Y : Type u} (φ : ConvergingGeneratingMap Y F) (e : Y ↪ X) :
    Function.Surjective e := by
  let ψ := φ.extendOne e
  let f := hι.liftConvergingGeneratingMap hι.hasOpenNormalBasisInClass ψ
  have he (x : X) : f (ι x) = Function.extend e φ 1 x :=
    hι.liftConvergingGeneratingMap_apply _ ψ x
  have hs : Function.Surjective f := by
    apply continuousMonoidHom_surjective_of_topologicallyGenerates_subset_range f ψ.generates
    rintro _ ⟨x, rfl⟩
    exact ⟨ι x, he x⟩
  obtain ⟨a, ha⟩ :=
    surjContinuousEndomorphismsAreAutomorphisms_of_topologicallyFinitelyGenerated hfg f hs
  intro x
  by_contra hx
  have h1 : f (ι x) = 1 := (he x).trans (Function.extend_apply' _ _ _ hx)
  exact (hι.injective_and_ne_one hC).2 x (a.injective <|
    (ha _).trans (h1.trans (map_one a).symm))

/-- Every finite generating set has cardinality at least the cardinality
of the basis. This includes the case of an initially infinite basis. -/
theorem mk_le_of_finite_generating_set (hC : C.Formation) [Nontrivial F]
    (Y : Set F) (hy : Y.Finite) (hg : TopologicallyGenerates Y) :
    Cardinal.mk X ≤ Cardinal.mk Y := by
  have hfg : TopologicallyFinitelyGenerated F := ⟨hy.toFinset, hy.coe_toFinset.symm ▸ hg⟩
  have : Finite Y := hy.to_subtype
  let φ : ConvergingGeneratingMap Y F :=
    ⟨Subtype.val, FamilyConvergesToOneAlongOpenSubgroups.of_finite_domain _,
      by rwa [Subtype.range_coe]⟩
  by_contra! hlt
  obtain ⟨e⟩ := (Cardinal.le_def Y X).mp hlt.le
  exact hlt.ne (Cardinal.mk_congr (Equiv.ofBijective e
    ⟨e.injective, hι.surjective_of_generating_embedding hC hfg φ e⟩))

end ProCGroups.FreeProC.IsEpimorphicallyFreeProCGroupOnConvergingSet
