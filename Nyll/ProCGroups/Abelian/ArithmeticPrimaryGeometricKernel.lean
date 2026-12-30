/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.ArithmeticPrimaryQuotient

/-! # The geometric kernel of the arithmetic primary quotient -/

@[expose] public section

noncomputable section

namespace ProCGroups.Abelian

universe u v

variable {P : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
  {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
  (p : ℕ) [Fact p.Prime] (π : P →ₜ* Γ) [CompactSpace π.toMonoidHom.ker]

local notation "D" => (π.toMonoidHom.ker)
local notation "K" => MonoidHom.ker
  (ContinuousMonoidHom.toMonoidHom (arithmeticPrimaryProjection p π))

/-- The original geometric subgroup maps to the kernel of the retained
arithmetic marking. -/
def arithmeticPrimaryGeometricMk : D →ₜ* K :=
  let f := (arithmeticPrimaryMk p D).comp (ContinuousMonoidHom.subtype D)
  { toMonoidHom := f.toMonoidHom.codRestrict K (fun d => d.property)
    continuous_toFun := f.continuous.subtype_mk _ }

/-- A primary class with trivial marking has an original geometric representative. -/
theorem arithmeticPrimaryGeometricMk_surjective :
    Function.Surjective (arithmeticPrimaryGeometricMk p π) := by
  intro g
  obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective (arithmeticPrimaryKernel p D) g.val
  have hd : π x = 1 := (congrArg (arithmeticPrimaryProjection p π) hx).trans g.property
  exact ⟨⟨x, hd⟩, Subtype.ext hx⟩

/-- The arithmetic projection kills exactly the primary kernel on geometric
representatives. -/
theorem arithmeticPrimaryGeometricMk_ker :
    (arithmeticPrimaryGeometricMk p π).toMonoidHom.ker = AbelianProPQuotient.kernel p D := by
  ext d
  change arithmeticPrimaryGeometricMk p π d = 1 ↔ _
  rw [Subtype.ext_iff]
  change ((d.val : P) : ArithmeticPrimaryQuotient p D) = 1 ↔ _
  rw [QuotientGroup.eq_one_iff (N := arithmeticPrimaryKernel p D) d.val]
  constructor
  · rintro ⟨x, hx, hxd⟩
    exact (Subtype.ext hxd : x = d) ▸ hx
  · intro hd
    exact ⟨d, hd, rfl⟩

variable [T2Space P]

local instance arithmeticPrimaryQuotient_t2 : T2Space (ArithmeticPrimaryQuotient p D) := by
  have : IsClosed (arithmeticPrimaryKernel p D : Set P) :=
    (AbelianProPQuotient.kernel_isClosed p D).isCompact.image
      continuous_subtypeVal |>.isClosed
  infer_instance

/-- A continuous surjection from a compact group to a Hausdorff group
identifies its target with the quotient by its literal kernel. -/
def continuousQuotientByKernelEquiv
    {G H : Type u} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space H]
    (f : G →ₜ* H) (hf : Function.Surjective f) : (G ⧸ f.toMonoidHom.ker) ≃ₜ* H := by
  let g := QuotientGroup.liftₜ f.toMonoidHom.ker f le_rfl
  exact ContinuousMulEquiv.ofBijectiveCompactToT2 g.toMonoidHom g.continuous
    ⟨QuotientGroup.kerLift_injective f.toMonoidHom, fun a => by
      obtain ⟨x, rfl⟩ := hf a
      exact ⟨QuotientGroup.mk' f.toMonoidHom.ker x, rfl⟩⟩

/-- The full primary geometric abelianization is the kernel of the retained
arithmetic marking, with the original quotient map. -/
def arithmeticPrimaryGeometricKernelEquiv :
    AbelianProPQuotient p D ≃ₜ* K :=
  let q := AbelianProPQuotient.mk p D
  let r := arithmeticPrimaryGeometricMk p π
  let e := continuousQuotientByKernelEquiv q (AbelianProPQuotient.surjective_mk p D)
  let e' := continuousQuotientByKernelEquiv r (arithmeticPrimaryGeometricMk_surjective p π)
  let h := QuotientGroup.congrₜ q.toMonoidHom.ker r.toMonoidHom.ker
    (ContinuousMulEquiv.refl D)
    (Subgroup.map_id _ |>.trans (arithmeticPrimaryGeometricMk_ker p π).symm)
  e.symm.trans (h.trans e')

/-- The identification as arithmetic kernel is the projection of every
original geometric representative. -/
theorem arithmeticPrimaryGeometricKernelEquiv_apply_mk (d : D) :
    arithmeticPrimaryGeometricKernelEquiv p π (AbelianProPQuotient.mk p D d) =
      arithmeticPrimaryGeometricMk p π d := by
  let q := AbelianProPQuotient.mk p D
  let r := arithmeticPrimaryGeometricMk p π
  let e := continuousQuotientByKernelEquiv q (AbelianProPQuotient.surjective_mk p D)
  let e' := continuousQuotientByKernelEquiv r (arithmeticPrimaryGeometricMk_surjective p π)
  let h := QuotientGroup.congrₜ q.toMonoidHom.ker r.toMonoidHom.ker
    (ContinuousMulEquiv.refl D)
    (Subgroup.map_id _ |>.trans (arithmeticPrimaryGeometricMk_ker p π).symm)
  have hd : e (QuotientGroup.mk' q.toMonoidHom.ker d) = q d := rfl
  change e' (h (e.symm (q d))) = r d
  rw [← hd, e.symm_apply_apply]
  rfl

end ProCGroups.Abelian
