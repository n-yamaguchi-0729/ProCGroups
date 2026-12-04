/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.IntrinsicFirstQuotient
public import Nyll.ProCGroups.Topologies.QuotientMaps

/-!
# Sigma arithmetic quotients under original maps and identifications

A continuous arithmetic map over a map of the original base groups descends
to the mixed quotients, with its marked projection, surjectivity, and kernel
preimage retained. This supplies functoriality for noninvertible maps.

An identification of an actual arithmetic group with its pointed stabilizer
identifies their Sigma mixed quotients whenever it identifies the geometric
subgroups. The construction retains original representatives and commutes
with the entire first geometric quotient and with arithmetic projection.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.Abelian.MixedAbelianProSigma

universe u v

section ContinuousArithmeticMaps

variable {P₁ P₂ : Type u}
  [Group P₁] [TopologicalSpace P₁] [IsTopologicalGroup P₁]
  [Group P₂] [TopologicalSpace P₂] [IsTopologicalGroup P₂]
  {Γ₁ Γ₂ : Type v}
  [Group Γ₁] [TopologicalSpace Γ₁] [Group Γ₂] [TopologicalSpace Γ₂]
  (sigma : Set ℕ) (π₁ : P₁ →ₜ* Γ₁) (π₂ : P₂ →ₜ* Γ₂)
  (f : P₁ →ₜ* P₂) (b : Γ₁ →ₜ* Γ₂)
  (h : ∀ x, π₂ (f x) = b (π₁ x))
  [CompactSpace π₁.toMonoidHom.ker]

include h in
/-- A continuous map over the original base map preserves the embedded mixed
kernel. Preservation follows from the actual map on geometric kernels. -/
theorem arithmeticKernel_le_comap_of_comm :
    arithmeticKernel sigma π₁.toMonoidHom.ker ≤
      (arithmeticKernel sigma π₂.toMonoidHom.ker).comap f.toMonoidHom := by
  let geometric : π₁.toMonoidHom.ker →ₜ* π₂.toMonoidHom.ker :=
    { toFun x := ⟨f x.val,
        (h x.val).trans ((congrArg b x.property).trans b.map_one)⟩
      map_one' := Subtype.ext f.map_one
      map_mul' x y := Subtype.ext (f.map_mul x.val y.val)
      continuous_toFun := (f.continuous_toFun.comp continuous_subtype_val).subtype_mk _ }
  rintro x ⟨d, hd, rfl⟩
  exact ⟨geometric d, map_kernel_le sigma geometric ⟨d, hd, rfl⟩, rfl⟩

variable [CompactSpace π₂.toMonoidHom.ker]

/-- Descent of a continuous arithmetic map to the actual Sigma mixed quotients.
The original map need not be invertible, as required for specialization. -/
def arithmeticMap :
    ArithmeticQuotient sigma π₁.toMonoidHom.ker →ₜ*
      ArithmeticQuotient sigma π₂.toMonoidHom.ker :=
  QuotientGroup.mapContinuousMonoidHom (N := arithmeticKernel sigma π₁.toMonoidHom.ker)
    (M := arithmeticKernel sigma π₂.toMonoidHom.ker) f
    (arithmeticKernel_le_comap_of_comm sigma π₁ π₂ f b h)

/-- The descended mixed map is the supplied arithmetic map on representatives. -/
@[simp] theorem arithmeticMap_apply_mk (x : P₁) :
    arithmeticMap sigma π₁ π₂ f b h (arithmeticMk sigma π₁.toMonoidHom.ker x) =
      arithmeticMk sigma π₂.toMonoidHom.ker (f x) := rfl

/-- Descent preserves the original commuting square over the marked base groups. -/
theorem arithmeticMap_over_base
    (x : ArithmeticQuotient sigma π₁.toMonoidHom.ker) :
    arithmeticProjection sigma π₂ (arithmeticMap sigma π₁ π₂ f b h x) =
      b (arithmeticProjection sigma π₁ x) := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective
    (arithmeticKernel sigma π₁.toMonoidHom.ker) x
  exact h g

/-- A surjective original arithmetic map induces a surjective mixed map. -/
theorem arithmeticMap_surjective (hf : Function.Surjective f) :
    Function.Surjective (arithmeticMap sigma π₁ π₂ f b h) := by
  intro y
  obtain ⟨q, rfl⟩ := QuotientGroup.mk'_surjective
    (arithmeticKernel sigma π₂.toMonoidHom.ker) y
  obtain ⟨x, rfl⟩ := hf q
  exact ⟨arithmeticMk sigma π₁.toMonoidHom.ker x, rfl⟩

/-- Pulling the mixed specialization kernel back to the original arithmetic
group gives exactly the preimage of the target mixed kernel. -/
theorem arithmeticMap_ker_comap :
    (arithmeticMap sigma π₁ π₂ f b h).toMonoidHom.ker.comap
        (arithmeticMk sigma π₁.toMonoidHom.ker).toMonoidHom =
      (arithmeticKernel sigma π₂.toMonoidHom.ker).comap f.toMonoidHom := by
  ext x
  change QuotientGroup.mk' (arithmeticKernel sigma π₂.toMonoidHom.ker) (f x) = 1 ↔
    f x ∈ arithmeticKernel sigma π₂.toMonoidHom.ker
  exact QuotientGroup.eq_one_iff (N := arithmeticKernel sigma π₂.toMonoidHom.ker) (f x)

end ContinuousArithmeticMaps

section GeometricSubgroups

variable {P Q : Type u}
  [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
  (sigma : Set ℕ) (D : Subgroup P) (E : Subgroup Q)
  [CompactSpace D] [CompactSpace E]
  (e : P ≃ₜ* Q) (hDE : D.map e.toMulEquiv.toMonoidHom = E)

include hDE in
/-- Identifying the original geometric subgroups identifies their embedded
Sigma kernels in the original arithmetic groups. -/
theorem arithmeticKernel_map_equiv :
    (arithmeticKernel sigma D).map e.toMulEquiv.toMonoidHom =
      arithmeticKernel sigma E := by
  have hmem (x : P) : e x ∈ E ↔ x ∈ D := by
    rw [← hDE]
    constructor
    · rintro ⟨y, hy, he⟩
      exact e.injective he ▸ hy
    · intro hx
      exact ⟨x, hx, rfl⟩
  let f : D →ₜ* E :=
    { toFun x := ⟨e x.val, (hmem x.val).mpr x.property⟩
      map_one' := Subtype.ext e.map_one
      map_mul' x y := Subtype.ext (e.map_mul x.val y.val)
      continuous_toFun := (e.continuous_toFun.comp continuous_subtype_val).subtype_mk _ }
  let g : E →ₜ* D :=
    { toFun y := ⟨e.symm y.val, (hmem (e.symm y.val)).mp
        ((e.apply_symm_apply y.val).symm ▸ y.property)⟩
      map_one' := Subtype.ext e.symm.map_one
      map_mul' x y := Subtype.ext (e.symm.map_mul x.val y.val)
      continuous_toFun := (e.symm.continuous_toFun.comp continuous_subtype_val).subtype_mk _ }
  ext y
  constructor
  · rintro ⟨x, ⟨d, hd, rfl⟩, rfl⟩
    exact ⟨f d, map_kernel_le sigma f ⟨d, hd, rfl⟩, rfl⟩
  · rintro ⟨d, hd, rfl⟩
    refine ⟨e.symm d.val, ?_, e.apply_symm_apply d.val⟩
    exact ⟨g d, map_kernel_le sigma g ⟨d, hd, rfl⟩, rfl⟩

variable [D.Normal] [E.Normal]

/-- The Sigma quotient identification induced by the original arithmetic
group identification, including its original topology. -/
def arithmeticCongr : ArithmeticQuotient sigma D ≃ₜ* ArithmeticQuotient sigma E :=
  QuotientGroup.congrₜ (arithmeticKernel sigma D) (arithmeticKernel sigma E) e
    (arithmeticKernel_map_equiv sigma D E e hDE)

/-- Original arithmetic representatives are carried by the original map. -/
@[simp] theorem arithmeticCongr_apply_mk (x : P) :
    arithmeticCongr sigma D E e hDE (arithmeticMk sigma D x) =
      arithmeticMk sigma E (e x) := rfl

/-- The induced Sigma comparison preserves the entire first quotient. -/
theorem arithmeticCongr_firstProjection [T2Space P] [T2Space Q]
    (x : ArithmeticQuotient sigma D) :
    firstProjection E sigma (arithmeticCongr sigma D E e hDE x) =
      arithmeticFirstCongr D E e hDE (firstProjection D sigma x) := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (arithmeticKernel sigma D) x
  rfl

end GeometricSubgroups

variable {P Q : Type u}
  [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
  {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
  (sigma : Set ℕ) (πP : P →ₜ* Γ) (πQ : Q →ₜ* Γ)
  [CompactSpace πP.toMonoidHom.ker] [CompactSpace πQ.toMonoidHom.ker]
  (e : P ≃ₜ* Q)

/-- The Sigma identification retains the original arithmetic labeling
whenever the original arithmetic identification does. -/
theorem arithmeticCongr_over_base
    (hker : πP.toMonoidHom.ker.map e.toMulEquiv.toMonoidHom = πQ.toMonoidHom.ker)
    (he : ∀ x, πQ (e x) = πP x)
    (x : ArithmeticQuotient sigma πP.toMonoidHom.ker) :
    arithmeticProjection sigma πQ
        (arithmeticCongr sigma πP.toMonoidHom.ker πQ.toMonoidHom.ker e hker x) =
      arithmeticProjection sigma πP x := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective
    (arithmeticKernel sigma πP.toMonoidHom.ker) x
  exact he g

end ProCGroups.Abelian.MixedAbelianProSigma
