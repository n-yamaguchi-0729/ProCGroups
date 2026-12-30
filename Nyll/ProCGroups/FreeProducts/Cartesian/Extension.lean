/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProducts.Cartesian.PointedSpace
public import Nyll.ProCGroups.FreeProducts.Cartesian.PrescribedValues
public import Nyll.ProCGroups.ProC.InverseLimits.FiniteQuotients

/-!
# The cartesian subgroup as a universal recipient

For every pro-`C` target, a continuous function on the direct product
trivial on both axes extends uniquely over the cartesian subgroup via
the mixed commutators. No quotient presentation of the space of
commutators is required.
-/

@[expose] public section

namespace ProCGroups.FiniteGroupClass

/-- An extension-closed variety is a full formation. -/
theorem Variety.fullFormation {C : FiniteGroupClass} (hC : C.Variety)
    (he : C.ExtensionClosed) : C.FullFormation :=
  ⟨⟨variety_formation hC C.isomClosed, fun N _ h ↦ hC.subgroupClosed N h, he⟩,
    hC.subgroupClosed⟩

end ProCGroups.FiniteGroupClass

namespace ProCGroups.FreeProducts.IsFreeProCProduct

open ProC Generation

universe u

variable {C : FiniteGroupClass.{u}}
    {A : Type u} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [CompactSpace A] [T2Space A] [TotallyDisconnectedSpace A]
    {B : Type u} [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    [CompactSpace B] [T2Space B] [TotallyDisconnectedSpace B]
    {F : Type u} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    {i : A →ₜ* F} {j : B →ₜ* F} (hF : IsFreeProCProduct (C := C) i j)
    (hA : HasOpenNormalBasisInClass C A) (hB : HasOpenNormalBasisInClass C B)

/-- Equality on mixed commutators detects equality of continuous
homomorphisms out of the cartesian subgroup. -/
theorem cartesian_hom_ext (hC : C.Variety)
    {Q : Type*} [Group Q] [TopologicalSpace Q] [T2Space Q]
    {f g : hF.cartesianSubgroup hA hB →ₜ* Q}
    (he : ∀ z, f (hF.cartesianLetter hA hB z) = g (hF.cartesianLetter hA hB z)) :
    f = g := by
  apply continuousMonoidHom_ext_of_topologicallyGenerates (hF.generates_cartesianBasis hA hB hC)
  rintro _ ⟨z, rfl⟩
  exact he z

/-- Continuous functions on the direct product trivial on both
axes correspond to homomorphisms on the cartesian subgroup. -/
theorem existsUnique_cartesian_lift (hC : C.Variety) (he : C.ExtensionClosed)
    {Q : Type u} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
    (hQ : HasOpenNormalBasisInClass C Q) (φ : A × B → Q)
    (hc : Continuous φ) (hl : ∀ a, φ (a, 1) = 1) (hr : ∀ b, φ (1, b) = 1) :
    ∃! f : hF.cartesianSubgroup hA hB →ₜ* Q,
      ∀ z, f (hF.cartesianLetter hA hB z) = φ z := by
  apply existsUnique_continuousExtension_of_finiteQuotients _
    (hasOpenNormalBasisInClassAcrossUniverses_iff.mpr hQ)
  intro R _ _ _ _ hR q
  obtain ⟨f, hf⟩ := hF.exists_cartesian_lift_of_axes hA hB
    (hC.fullFormation he).melnikovFormation hR (q ∘ φ) (q.continuous.comp hc)
    (fun a ↦ (congrArg q (hl a)).trans (map_one q))
    (fun b ↦ (congrArg q (hr b)).trans (map_one q))
  exact ⟨f, hf, fun g hg ↦ hF.cartesian_hom_ext hA hB hC fun z ↦ (hg z).trans (hf z).symm⟩

end ProCGroups.FreeProducts.IsFreeProCProduct
