/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProducts.Cartesian.Subgroup
public import Nyll.ProCGroups.FreeProducts.Cartesian.TwistedLift
public import Nyll.ProCGroups.Cohomology.ContinuousMapFiniteStage

/-!
# Prescribing the values of all mixed commutators

Every continuous map to a finite group which is trivial on both
axes factors through a finite quotient of the direct product.
Reading the coordinate at the identity in a twisted wreath product
then realizes all its values by a homomorphism on the kernel.
-/

@[expose] public section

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

open WreathProducts

omit [IsTopologicalGroup F] in
/-- Prescribe values via an arbitrary finite quotient of the
direct product, without requiring separate quotients of the
individual factors. -/
theorem exists_cartesian_lift_of_quotient (hC : C.MelnikovFormation)
    {Q : Type u} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
    {R : Type u} [Group R] [TopologicalSpace R] [DiscreteTopology R] [Finite R]
    (hQ : HasOpenNormalBasisInClass C Q) (hR : HasOpenNormalBasisInClass C R)
    (q : A × B →ₜ* R) (t : R → Q)
    (hl : ∀ a, t (q (a, 1)) = 1) (hr : ∀ b, t (q (1, b)) = 1) :
    ∃ f : hF.cartesianSubgroup hA hB →ₜ* Q,
      ∀ z, f (hF.cartesianLetter hA hB z) = t (q z) := by
  let p := hF.cartesianProjection hA hB
  obtain ⟨ψ, he, hu, hv⟩ := hF.exists_twisted_lift hC hQ hR (q.comp p) t
  have hk (g) (hg : g ∈ hF.cartesianSubgroup hA hB) : (ψ g).right = 1 :=
    (he g).trans ((congrArg q ((hF.mem_cartesianSubgroup hA hB).mp hg)).trans (map_one q))
  refine ⟨coordinateOnKernel ψ _ hk 1, ?_⟩
  rintro ⟨a, b⟩
  have hx : ψ (i a) = twistedSection t (q (a, 1)) :=
    (hu a).trans (congrArg (twistedSection t ∘ q) (hF.cartesianProjection_left hA hB a))
  have hy : ψ (j b) = SemidirectProduct.inr (q (1, b)) :=
    (hv b).trans (congrArg (SemidirectProduct.inr ∘ q) (hF.cartesianProjection_right hA hB b))
  have hm : q (a, 1) * q (1, b) = q (a, b) := by
    rw [← map_mul, Prod.mk_mul_mk, mul_one, one_mul]
  have hc : Commute (q (a, 1)) (q (1, b)) := by
    change q (a, 1) * q (1, b) = q (1, b) * q (a, 1)
    rw [hm, ← map_mul, Prod.mk_mul_mk, one_mul, mul_one]
  have ht : t 1 = 1 := by rw [← map_one q]; exact hl 1
  change (ψ ((i a)⁻¹ * (j b)⁻¹ * i a * j b)).left 1 = _
  rw [map_mul, map_mul, map_mul, map_inv, map_inv, hx, hy]
  exact (mixed_commutator_left t hc ht (hl a) (hr b)).trans (congrArg t hm)

/-- Realization of a continuous array of values in a finite member
of `C`. The two identity axes are the only compatibility conditions. -/
theorem exists_cartesian_lift_of_axes (hC : C.MelnikovFormation)
    {Q : Type u} [Group Q] [TopologicalSpace Q] [DiscreteTopology Q] (hQ : C Q)
    (φ : A × B → Q) (hc : Continuous φ)
    (hl : ∀ a, φ (a, 1) = 1) (hr : ∀ b, φ (1, b) = 1) :
    ∃ f : hF.cartesianSubgroup hA hB →ₜ* Q,
      ∀ z, f (hF.cartesianLetter hA hB z) = φ z := by
  have := C.finite hQ
  have hp := hF.hasBasis_product hA hB hC.formation
  obtain ⟨U, t, _, rfl⟩ :=
    ClassFieldTower.Cohomology.exists_openNormalSubgroupInClass_factor_continuousMap_finite
      hC.formation hp φ hc
  exact hF.exists_cartesian_lift_of_quotient hA hB hC
    (HasOpenNormalBasisInClass.of_finite_discrete_mem hQ)
    (HasOpenNormalBasisInClass.of_finite_discrete_mem U.property)
    (OpenNormalSubgroupInClass.quotientProj U) t hl hr

end ProCGroups.FreeProducts.IsFreeProCProduct
