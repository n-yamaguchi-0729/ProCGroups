/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.Pointed.Comparison
public import Nyll.ProCGroups.FreeProC.ResidualQuotients.Epimorphisms

/-!
# Changing formation for a pointed free group

No hereditary hypothesis is imposed on either formation.
The universal property for generating maps gives an epimorphism,
so it factors through the appropriate residual quotient.
-/

@[expose] public section

namespace ProCGroups.FreeProC.IsEpimorphicallyPointedFreeProCGroupOn

open FiniteGroupClass Generation ProC

universe u

variable {C : FiniteGroupClass.{u}} {X : Type u} [TopologicalSpace X] {x₀ : X}
    {F : Type u} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    {ι : X → F} (hι : IsEpimorphicallyPointedFreeProCGroupOn (C := C) X x₀ F ι)

variable {D : FiniteGroupClass.{u}} (hD : D.Formation)
    (hDC : ∀ {Q : Type u} [Group Q], D Q → C Q)

attribute [local instance] proCResidualCore_isClosed residualQuotient_totallyDisconnectedSpace

include hι hD hDC in
/-- **Ribes–Zalesskii, Proposition 3.4.2.** The maximal pro-`D` quotient
of a pointed free pro-`C` group is pointed free pro-`D` on the same
space whenever `D` is a subformation of `C`. -/
theorem residualQuotient :
    IsEpimorphicallyPointedFreeProCGroupOn (C := D) X x₀ (F ⧸ proCResidualCore D F)
      ((QuotientGroup.mk' _) ∘ ι) := by
  let R := proCResidualCore D F
  let q := ContinuousMonoidHom.quotientMk R
  have hs : Function.Surjective q := QuotientGroup.mk'_surjective _
  have hg : TopologicallyGenerates (Set.range (q ∘ ι)) := by
    rw [Set.range_comp]
    exact topologicallyGenerates_image_of_continuousMonoidHom_surjective q hs hι.generates_range
  refine ⟨proCResidualCoreQuotient_hasOpenNormalBasisInClass hD,
    q.continuous.comp hι.continuous_ι, (congrArg q hι.map_base).trans (map_one q), hg, ?_⟩
  intro G _ _ _ _ _ _ hG φ hc hb hgen
  let f := hι.lift (hG.mono hDC) φ hc hb hgen
  have hf : Function.Surjective f := hι.lift_surjective _ _ _ _ _
  obtain ⟨g, he, _⟩ := existsUnique_descend_residualQuotient f hf hG
  have he' (x : X) : g (q (ι x)) = φ x :=
    (DFunLike.congr_fun he (ι x)).trans (hι.lift_apply _ _ _ _ _ x)
  refine ⟨g.toMonoidHom, ⟨g.continuous, he'⟩, ?_⟩
  rintro a ⟨ha, ha'⟩
  have h : (⟨a, ha⟩ : F ⧸ R →ₜ* G) = g := by
    apply continuousMonoidHom_ext_of_topologicallyGenerates hg
    rintro _ ⟨x, rfl⟩
    exact (ha' x).trans (he' x).symm
  exact congrArg ContinuousMonoidHom.toMonoidHom h

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    {κ : X → G} (hκ : IsEpimorphicallyPointedFreeProCGroupOn (C := D) X x₀ G κ)

/-- The canonical marked isomorphism with any chosen smaller-formation model. -/
noncomputable def residualQuotientEquiv : (F ⧸ proCResidualCore D F) ≃ₜ* G :=
  (hι.residualQuotient hD hDC).equiv hκ

/-- The equivalence preserves each marked generator. -/
@[simp]
theorem residualQuotientEquiv_apply (x : X) :
    hι.residualQuotientEquiv hD hDC hκ (QuotientGroup.mk' _ (ι x)) = κ x :=
  (hι.residualQuotient hD hDC).equiv_apply hκ x

end ProCGroups.FreeProC.IsEpimorphicallyPointedFreeProCGroupOn
