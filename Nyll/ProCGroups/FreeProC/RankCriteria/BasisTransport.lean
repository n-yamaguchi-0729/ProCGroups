/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.Converging.BasisEquiv
public import Nyll.ProCGroups.ProC.Subgroups.Closed

/-!
# Transporting convergent free bases through isomorphisms
-/

@[expose] public section

namespace ProCGroups.FreeProC.IsEpimorphicallyFreeProCGroupOnConvergingSet

open FiniteGroupClass Generation ProC

universe u

variable {C : FiniteGroupClass.{u}} {X : Type u}
    {F : Type u} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    {ι : X → F} (hι : IsEpimorphicallyFreeProCGroupOnConvergingSet (C := C) X F ι)

include hι

/-- A topological group isomorphism transports a free convergent basis
to a free convergent basis, with the same index type. -/
theorem transport
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] (e : F ≃ₜ* G) :
    IsEpimorphicallyFreeProCGroupOnConvergingSet (C := C) X G (e ∘ ι) := by
  let f : F →ₜ* G := ⟨e.toMulEquiv.toMonoidHom, e.continuous⟩
  have hg : TopologicallyGenerates (Set.range (e ∘ ι)) := by
    rw [Set.range_comp]
    exact topologicallyGenerates_image_of_continuousMonoidHom_surjective f e.surjective
      hι.generates_range
  refine ⟨hι.hasOpenNormalBasisInClass.ofContinuousMulEquiv e,
    hι.convergesToOneAlongOpenSubgroups.comp f, hg, ?_⟩
  intro B _ _ _ _ _ _ hb φ hc ht
  let p := hι.liftHom hb φ hc ht
  let q : G →* B := p.toMonoidHom.comp e.symm.toMulEquiv.toMonoidHom
  have hq : Continuous q := p.continuous.comp e.symm.continuous
  have he (x) : q ((e ∘ ι) x) = φ x :=
    (congrArg p (e.symm_apply_apply (ι x))).trans (hι.liftHom_apply hb φ hc ht x)
  refine ⟨q, ⟨hq, he⟩, ?_⟩
  rintro r ⟨hr, hr'⟩
  have h : (⟨r, hr⟩ : G →ₜ* B) = ⟨q, hq⟩ := by
    apply continuousMonoidHom_ext_of_topologicallyGenerates hg
    rintro _ ⟨x, rfl⟩
    exact (hr' x).trans (he x).symm
  exact congrArg ContinuousMonoidHom.toMonoidHom h

end ProCGroups.FreeProC.IsEpimorphicallyFreeProCGroupOnConvergingSet
