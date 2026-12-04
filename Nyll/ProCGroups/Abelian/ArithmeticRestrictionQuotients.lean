/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.ArithmeticRestriction
public import Nyll.ProCGroups.Topologies.ContinuousMulEquiv
public import Nyll.ProCGroups.Topologies.QuotientMaps

/-!
# Arithmetic quotients on an actual open constant preimage

Restricting the original arithmetic group to the inverse image of an open
constant subgroup commutes with the full first quotient and the Sigma mixed
quotient. The equivalences take a representative to its original quotient
class, with the induced subgroup topology. Thus they retain the pointed
inclusion used by actual finite constant covers.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.Abelian

universe u v

variable {P : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
  {Γ : Type v} [Group Γ] [TopologicalSpace Γ]

/-- The arithmetic inverse image carries its underlying subgroup's topological group structure. -/
instance arithmeticPreimage_isTopologicalGroup
    (π : P →ₜ* Γ) (G : OpenSubgroup Γ) :
    IsTopologicalGroup (G.comap π.toMonoidHom π.continuous_toFun) :=
  inferInstanceAs (IsTopologicalGroup
    (G.comap π.toMonoidHom π.continuous_toFun).toSubgroup)

local instance arithmeticPreimage_compactSpace [CompactSpace P]
    (π : P →ₜ* Γ) (G : OpenSubgroup Γ) :
    CompactSpace (G.comap π.toMonoidHom π.continuous_toFun) :=
  (G.comap π.toMonoidHom π.continuous_toFun).isClosed.isClosedEmbedding_subtypeVal.compactSpace

local instance restrictedGeometric_compactSpace
    (π : P →ₜ* Γ) [CompactSpace π.toMonoidHom.ker] (G : OpenSubgroup Γ) :
    CompactSpace (π.toMonoidHom.ker.subgroupOf
      (G.comap π.toMonoidHom π.continuous_toFun).toSubgroup) := by
  have hle : π.toMonoidHom.ker ≤
      (G.comap π.toMonoidHom π.continuous_toFun).toSubgroup := by
    intro x hx
    change π x ∈ G
    rw [show π x = 1 from hx]
    exact G.one_mem
  exact (Subgroup.subgroupOfContinuousMulEquivOfLe hle).symm.toHomeomorph.compactSpace

/-- Quotienting an arithmetic preimage agrees with taking the preimage after quotienting. -/
def quotientPreimageEquiv [CompactSpace P] [T2Space P]
    (π : P →ₜ* Γ) (G : OpenSubgroup Γ)
    (N : Subgroup P) [N.Normal] (hN : N ≤ π.toMonoidHom.ker)
    (hclosed : IsClosed (N : Set P))
    (K : Subgroup (G.comap π.toMonoidHom π.continuous_toFun)) [K.Normal]
    (hK : K.map (G.comap π.toMonoidHom π.continuous_toFun).toSubgroup.subtype = N) :
    ((G.comap π.toMonoidHom π.continuous_toFun) ⧸ K) ≃ₜ*
      G.comap (QuotientGroup.liftₜ N π hN).toMonoidHom
        (QuotientGroup.liftₜ N π hN).continuous_toFun := by
  let H := G.comap π.toMonoidHom π.continuous_toFun
  let q : P →ₜ* P ⧸ N :=
    { toMonoidHom := QuotientGroup.mk' N
      continuous_toFun := QuotientGroup.continuous_mk }
  let p := QuotientGroup.liftₜ N π hN
  let J := G.comap p.toMonoidHom p.continuous_toFun
  let f : H →ₜ* J :=
    { toFun x := ⟨q x.val, x.property⟩
      map_one' := Subtype.ext q.map_one
      map_mul' x y := Subtype.ext (q.map_mul x.val y.val)
      continuous_toFun := (q.continuous_toFun.comp continuous_subtype_val).subtype_mk _ }
  have hker : f.toMonoidHom.ker = K := by
    ext x
    change f x = 1 ↔ x ∈ K
    rw [Subtype.ext_iff]
    change ((x.val : P) : P ⧸ N) = 1 ↔ x ∈ K
    rw [QuotientGroup.eq_one_iff, ← hK]
    constructor
    · rintro ⟨y, hy, he⟩
      exact (Subtype.ext he : y = x) ▸ hy
    · intro hx
      exact ⟨x, hx, rfl⟩
  let F := QuotientGroup.liftₜ K f hker.symm.le
  have : IsClosed (N : Set P) := hclosed
  apply ContinuousMulEquiv.ofBijectiveCompactToT2 F.toMonoidHom F.continuous_toFun
  constructor
  · apply (QuotientGroup.injective_lift_iff K f.toMonoidHom hker.symm.le).mpr
    exact hker.symm
  · rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N y
    have hx : x ∈ H := hy
    exact ⟨QuotientGroup.mk' K ⟨x, hx⟩, rfl⟩

variable [CompactSpace P] [T2Space P]
  (π : P →ₜ* Γ) [CompactSpace π.toMonoidHom.ker] (G : OpenSubgroup Γ)

/-- The full first quotient of the actual arithmetic preimage is the
arithmetic preimage in the original full first quotient. -/
def arithmeticFirstRestrictionEquiv :
    ArithmeticFirstQuotient (π.toMonoidHom.ker.subgroupOf
        (G.comap π.toMonoidHom π.continuous_toFun).toSubgroup) ≃ₜ*
      G.comap (arithmeticFirstProjection π).toMonoidHom
        (arithmeticFirstProjection π).continuous_toFun := by
  let H := G.comap π.toMonoidHom π.continuous_toFun
  have hle : π.toMonoidHom.ker ≤ H.toSubgroup := by
    intro x hx
    change π x ∈ G
    rw [show π x = 1 from hx]
    exact G.one_mem
  have : (arithmeticFirstKernel (π.toMonoidHom.ker.subgroupOf
      (G.comap π.toMonoidHom π.continuous_toFun).toSubgroup)).Normal :=
    arithmeticFirstKernel_normal (π.toMonoidHom.ker.subgroupOf
      (G.comap π.toMonoidHom π.continuous_toFun).toSubgroup)
  exact quotientPreimageEquiv π G (arithmeticFirstKernel π.toMonoidHom.ker)
    (by rintro x ⟨d, _, rfl⟩; exact d.property)
    (arithmeticFirstKernel_isClosed π.toMonoidHom.ker)
    (arithmeticFirstKernel (π.toMonoidHom.ker.subgroupOf
      (G.comap π.toMonoidHom π.continuous_toFun).toSubgroup))
    (arithmeticFirstKernel_subgroupOf_map π.toMonoidHom.ker
      (G.comap π.toMonoidHom π.continuous_toFun).toSubgroup hle)

/-- The first-layer restriction comparison retains the original arithmetic representative. -/
@[simp] theorem arithmeticFirstRestrictionEquiv_apply_mk
    (x : G.comap π.toMonoidHom π.continuous_toFun) :
    (arithmeticFirstRestrictionEquiv π G
        (arithmeticFirstMk (π.toMonoidHom.ker.subgroupOf
          (G.comap π.toMonoidHom π.continuous_toFun).toSubgroup) x) :
      ArithmeticFirstQuotient π.toMonoidHom.ker) =
        arithmeticFirstMk π.toMonoidHom.ker x.val := rfl

namespace MixedAbelianProSigma

variable (sigma : Set ℕ)

/-- The Sigma mixed quotient of the actual arithmetic preimage is the
arithmetic preimage inside the original Sigma mixed quotient. -/
def arithmeticRestrictionEquiv :
    ArithmeticQuotient sigma (π.toMonoidHom.ker.subgroupOf
        (G.comap π.toMonoidHom π.continuous_toFun).toSubgroup) ≃ₜ*
      G.comap (arithmeticProjection sigma π).toMonoidHom
        (arithmeticProjection sigma π).continuous_toFun := by
  let H := G.comap π.toMonoidHom π.continuous_toFun
  have hle : π.toMonoidHom.ker ≤ H.toSubgroup := by
    intro x hx
    change π x ∈ G
    rw [show π x = 1 from hx]
    exact G.one_mem
  have : (arithmeticKernel sigma (π.toMonoidHom.ker.subgroupOf
      (G.comap π.toMonoidHom π.continuous_toFun).toSubgroup)).Normal :=
    arithmeticKernel_normal sigma (π.toMonoidHom.ker.subgroupOf
      (G.comap π.toMonoidHom π.continuous_toFun).toSubgroup)
  exact quotientPreimageEquiv π G (arithmeticKernel sigma π.toMonoidHom.ker)
    (by rintro x ⟨d, _, rfl⟩; exact d.property)
    (arithmeticKernel_isClosed sigma π.toMonoidHom.ker)
    (arithmeticKernel sigma (π.toMonoidHom.ker.subgroupOf
      (G.comap π.toMonoidHom π.continuous_toFun).toSubgroup))
    (arithmeticKernel_subgroupOf_map sigma π.toMonoidHom.ker
      (G.comap π.toMonoidHom π.continuous_toFun).toSubgroup hle)

/-- The Sigma restriction comparison is evaluated by the original quotient projection. -/
@[simp] theorem arithmeticRestrictionEquiv_apply_mk
    (x : G.comap π.toMonoidHom π.continuous_toFun) :
    (arithmeticRestrictionEquiv π G sigma
        (arithmeticMk sigma (π.toMonoidHom.ker.subgroupOf
          (G.comap π.toMonoidHom π.continuous_toFun).toSubgroup) x) :
      ArithmeticQuotient sigma π.toMonoidHom.ker) =
        arithmeticMk sigma π.toMonoidHom.ker x.val := rfl

/-- Restriction commutes with the projection to the entire first abelian layer,
using the same original element on both quotient paths. -/
theorem arithmeticRestrictionEquiv_firstProjection
    (x : ArithmeticQuotient sigma (π.toMonoidHom.ker.subgroupOf
      (G.comap π.toMonoidHom π.continuous_toFun).toSubgroup)) :
    (arithmeticFirstRestrictionEquiv π G
        (firstProjection (π.toMonoidHom.ker.subgroupOf
          (G.comap π.toMonoidHom π.continuous_toFun).toSubgroup) sigma x) :
      ArithmeticFirstQuotient π.toMonoidHom.ker) =
        firstProjection π.toMonoidHom.ker sigma (arithmeticRestrictionEquiv π G sigma x) := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective
    (arithmeticKernel sigma (π.toMonoidHom.ker.subgroupOf
      (G.comap π.toMonoidHom π.continuous_toFun).toSubgroup)) x
  rfl

end MixedAbelianProSigma

end ProCGroups.Abelian
