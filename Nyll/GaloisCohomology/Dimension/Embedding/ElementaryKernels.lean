/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.Dimension.Embedding.ExtensionTopology
public import Mathlib.GroupTheory.PGroup

/-!
# Elementary abelian kernels of cocycle extensions

The inclusion into the twisted product identifies the coefficient
group with the kernel of the projection. Thus a finite p-killed module
gives an extension with finite elementary abelian p-kernel.
-/

@[expose] public section

noncomputable section

open CategoryTheory TopRep ContRepresentation

namespace ContinuousCohomology

universe u

variable {G : Type u} [Group G] [TopologicalSpace G]
  {A : TopRep.{u} ℤ G}

/-- A finite abelian group of exponent dividing p, including the
trivial group. In dimension criteria p is assumed prime. -/
structure IsFiniteElementaryAbelian (p : ℕ) (K : Type*) [Group K] : Prop where
  /-- The group is finite. -/
  finite : Finite K
  /-- All elements commute. -/
  commutative : IsMulCommutative K
  /-- Each element is killed by p. -/
  pow_eq_one : ∀ x : K, x ^ p = 1

namespace IsFiniteElementaryAbelian

variable {p : ℕ} {K L : Type*} [Group K] [Group L]

/-- Finite elementary abelian groups are p-groups. -/
theorem isPGroup (h : IsFiniteElementaryAbelian p K) : IsPGroup p K :=
  fun x ↦ ⟨1, by rw [pow_one, h.pow_eq_one]⟩

/-- Transport across a group isomorphism. -/
theorem of_mulEquiv (h : IsFiniteElementaryAbelian p K) (e : K ≃* L) :
    IsFiniteElementaryAbelian p L := by
  let := h.finite
  refine ⟨Finite.of_equiv K e.toEquiv, e.isMulCommutative.mp h.commutative, fun y ↦ ?_⟩
  obtain ⟨x, rfl⟩ := e.surjective y
  rw [← map_pow, h.pow_eq_one, map_one]

omit [TopologicalSpace G] in
/-- A finite p-killed module has elementary abelian underlying group. -/
theorem of_module [Finite A] (h : ∀ a : A, p • a = 0) :
    IsFiniteElementaryAbelian p (Multiplicative A) := by
  refine ⟨inferInstance, inferInstance, fun a ↦ ?_⟩
  apply Multiplicative.toAdd.injective
  rw [toAdd_pow, h]
  rfl

end IsFiniteElementaryAbelian

namespace FactorSet.Extension

variable (c : FactorSet A) (hc : c.Normalized)

/-- The projection kernel is a copy of the coefficient group. -/
def kernelEquiv : Multiplicative A ≃* (projection c hc).toMonoidHom.ker where
  toFun a := ⟨⟨a.toAdd, 1⟩, rfl⟩
  invFun x := Multiplicative.ofAdd x.val.coeff
  left_inv _ := rfl
  right_inv x := Subtype.ext (ext rfl (show 1 = x.val.base from x.property.symm))
  map_mul' a b := by
    refine Subtype.ext (ext ?_ (one_mul _).symm)
    change a.toAdd + b.toAdd = a.toAdd + A.ρ 1 b.toAdd + c.value 1 1
    rw [act_one, show c.value 1 1 = 0 from hc, add_zero]

/-- A finite module annihilated by p gives a finite elementary abelian
kernel in the corresponding extension. -/
theorem elementary_kernel {p : ℕ} [Finite A] (h : ∀ a : A, p • a = 0) :
    IsFiniteElementaryAbelian p (projection c hc).toMonoidHom.ker :=
  (IsFiniteElementaryAbelian.of_module h).of_mulEquiv (kernelEquiv c hc)

end FactorSet.Extension
end ContinuousCohomology
