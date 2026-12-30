/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProducts.Embeddings.CartesianMap
public import Nyll.ProCGroups.FreeProducts.Cartesian.Extension
import Mathlib.Topology.Category.LightProfinite.Injective

/-!
# Extending maps between cartesian subgroups

A continuous function on a product of compact subgroups with
finite target extends to the entire product. Normalization along
both coordinate axes gives a lift from the larger cartesian
subgroup for every finite quotient of the smaller one.
-/

@[expose] public section

namespace ProCGroups.FreeProducts.IsFreeProCProduct

open ProC

universe u

variable {C : FiniteGroupClass.{u}}
    {A : Type u} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [CompactSpace A] [T2Space A] [TotallyDisconnectedSpace A]
    {B : Type u} [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    [CompactSpace B] [T2Space B] [TotallyDisconnectedSpace B]
    {F : Type u} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    {i : A →ₜ* F} {j : B →ₜ* F} (hF : IsFreeProCProduct (C := C) i j)
    {X : Type u} [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
    [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X]
    {Y : Type u} [Group Y] [TopologicalSpace Y] [IsTopologicalGroup Y]
    [CompactSpace Y] [T2Space Y] [TotallyDisconnectedSpace Y]
    {P : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [CompactSpace P] [T2Space P] [TotallyDisconnectedSpace P]
    {k : X →ₜ* P} {l : Y →ₜ* P} (hP : IsFreeProCProduct (C := C) k l)
    (f : A →ₜ* X) (g : B →ₜ* Y)
    (hA : HasOpenNormalBasisInClass C A) (hB : HasOpenNormalBasisInClass C B)
    (hX : HasOpenNormalBasisInClass C X) (hY : HasOpenNormalBasisInClass C Y)

omit [IsTopologicalGroup A] [T2Space A] [TotallyDisconnectedSpace A]
    [IsTopologicalGroup B] [T2Space B] [TotallyDisconnectedSpace B]
    [IsTopologicalGroup X] [IsTopologicalGroup Y] in
private theorem extend_axes (hf : Function.Injective f) (hg : Function.Injective g)
    {Q : Type u} [Group Q] [TopologicalSpace Q] [DiscreteTopology Q] [Finite Q]
    (φ : A × B → Q) (hc : Continuous φ)
    (hl : ∀ a, φ (a, 1) = 1) (hr : ∀ b, φ (1, b) = 1) :
    ∃ ψ : X × Y → Q, Continuous ψ ∧ (∀ x, ψ (x, 1) = 1) ∧
      (∀ y, ψ (1, y) = 1) ∧ ∀ z : A × B, ψ (f z.1, g z.2) = φ z := by
  obtain ⟨p, hp, -, he⟩ :=
    Profinite.exists_lift_of_finite_of_injective_of_surjective (f.prodMap g)
      (f.prodMap g).continuous (hf.prodMap hg) (fun _ : Q ↦ ())
      (fun _ ↦ ⟨1, rfl⟩) φ hc (fun _ ↦ ()) continuous_const rfl
  have h (a b) : p (f a, g b) = φ (a, b) := congrFun he (a, b)
  have ha (a) : p (f a, 1) = 1 := by rw [← map_one g, h, hl]
  have hb (b) : p (1, g b) = 1 := by rw [← map_one f, h, hr]
  have ho : p (1, 1) = 1 := by rw [← map_one f, ha]
  refine ⟨fun z ↦ (p (z.1, 1))⁻¹ * p z * (p (1, z.2))⁻¹, ?_, ?_, ?_, ?_⟩
  · exact (((hp.comp (continuous_fst.prodMk continuous_const)).inv).mul hp).mul
      (hp.comp (continuous_const.prodMk continuous_snd)).inv
  · intro x
    simp only [inv_mul_cancel, ho, inv_one, one_mul]
  · intro y
    simp only [ho, inv_one, one_mul, mul_inv_cancel]
  · rintro ⟨a, b⟩
    simp only [ha, hb, h, inv_one, one_mul, mul_one]

/-- With injective factor maps, every continuous homomorphism from
the smaller cartesian subgroup to a finite group in the class
extends over the larger cartesian subgroup. -/
theorem exists_extension_mapCartesian (hC : C.Variety) (he : C.ExtensionClosed)
    (hf : Function.Injective f) (hg : Function.Injective g)
    {Q : Type u} [Group Q] [TopologicalSpace Q] [DiscreteTopology Q]
    (hQ : C Q) (q : hF.cartesianSubgroup hA hB →ₜ* Q) :
    ∃ p : hP.cartesianSubgroup hX hY →ₜ* Q,
      p.comp (hF.mapCartesian hP f g hA hB hX hY) = q := by
  let : Finite Q := C.finite_of_mem hQ
  obtain ⟨ψ, hc, hl, hr, hm⟩ := extend_axes f g hf hg (q ∘ hF.cartesianLetter hA hB)
    (q.continuous.comp (hF.continuous_cartesianLetter hA hB))
    (fun a ↦ (congrArg q (hF.cartesianLetter_one_right hA hB a)).trans (map_one q))
    (fun b ↦ (congrArg q (hF.cartesianLetter_one_left hA hB b)).trans (map_one q))
  obtain ⟨p, hp⟩ := hP.exists_cartesian_lift_of_axes hX hY
    (hC.fullFormation he).melnikovFormation hQ ψ hc hl hr
  refine ⟨p, hF.cartesian_hom_ext hA hB hC ?_⟩
  intro z
  exact (congrArg p (hF.mapCartesian_cartesianLetter hP f g hA hB hX hY z)).trans
    ((hp _).trans (hm z))

end ProCGroups.FreeProducts.IsFreeProCProduct
