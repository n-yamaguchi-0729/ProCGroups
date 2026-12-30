/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/
module

public import Nyll.ProCGroups.ProC.MaximalQuotients.ArithmeticProPQuotient
public import Nyll.ProCGroups.ProC.MaximalQuotients.ResidualIdempotence
public import Nyll.ProCGroups.FiniteGroups.PGroupFormation

/-!
# Geometric pro-p reduction of an original arithmetic covering subgroup

A covering subgroup of the geometrically pro-p arithmetic quotient has an original preimage
in the full arithmetic group. Reducing that original cover's geometric kernel to pro-p
recovers the covering subgroup itself. This follows from residual-core restriction for a
full formation; no assertion about an arbitrary quotient preserving torsion-freeness or
covering data is used.
-/

@[expose] public section
noncomputable section

namespace ProCGroups.ProC

universe u v

local instance compactProPCoverKernel
    {P Γ : Type*} [Group P] [TopologicalSpace P] [CompactSpace P]
    [Group Γ] [TopologicalSpace Γ] [T2Space Γ] (π : P →ₜ* Γ) :
    CompactSpace π.toMonoidHom.ker :=
  (ContinuousMonoidHom.isClosed_ker π).isClosedEmbedding_subtypeVal.compactSpace

local instance compactProPCoverOpen
    {P : Type*} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [CompactSpace P] (H : OpenSubgroup P) : CompactSpace (H : Subgroup P) :=
  H.isClosed.isClosedEmbedding_subtypeVal.compactSpace

variable (p : ℕ) [Fact p.Prime]
    {P : Type u} {Γ : Type v}
    [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [CompactSpace P] [T2Space P] [TotallyDisconnectedSpace P]
    [Group Γ] [TopologicalSpace Γ] [T2Space Γ]
    (π : P →ₜ* Γ)
    (H : OpenSubgroup (ArithmeticProPQuotient p π.toMonoidHom.ker))

/-- The original arithmetic covering subgroup under geometric pro-p reduction. -/
def arithmeticProPCoverPreimage : OpenSubgroup P :=
  H.comap (arithmeticProPMk p π.toMonoidHom.ker).toMonoidHom
    (arithmeticProPMk p π.toMonoidHom.ker).continuous

/-- The original arithmetic projection on the original covering subgroup. -/
def arithmeticProPCoverBase : (arithmeticProPCoverPreimage p π H : Subgroup P) →ₜ* Γ :=
  π.comp ⟨(arithmeticProPCoverPreimage p π H : Subgroup P).subtype, continuous_subtypeVal⟩

/-- The original geometric pro-p quotient restricted to its covering preimage. -/
def arithmeticProPCoverMap :
    (arithmeticProPCoverPreimage p π H : Subgroup P) →ₜ*
      (H : Subgroup (ArithmeticProPQuotient p π.toMonoidHom.ker)) :=
  ContinuousMonoidHom.restrictPreimage (arithmeticProPMk p π.toMonoidHom.ker)
    (H : Subgroup (ArithmeticProPQuotient p π.toMonoidHom.ker))

/-- The restricted quotient kills exactly the pro-p residual core of the
original cover's geometric kernel, embedded in its original arithmetic group. -/
theorem arithmeticProPCoverMap_ker :
    (arithmeticProPCoverMap p π H).toMonoidHom.ker =
      arithmeticProPKernel p (arithmeticProPCoverBase p π H).toMonoidHom.ker := by
  let D := π.toMonoidHom.ker
  let Hpre := arithmeticProPCoverPreimage p π H
  let K := (arithmeticProPCoverBase p π H).toMonoidHom.ker
  let U : OpenSubgroup D := Hpre.comap D.subtype continuous_subtypeVal
  let e : (U : Subgroup D) →ₜ* K :=
    { toFun z := ⟨⟨z.val.val, z.property⟩, z.val.property⟩
      map_one' := Subtype.ext (Subtype.ext rfl)
      map_mul' _ _ := Subtype.ext (Subtype.ext rfl)
      continuous_toFun :=
        ((continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk
          (fun z => z.property)).subtype_mk (fun z => z.val.property) }
  let i : K →ₜ* D :=
    { toFun z := ⟨z.val.val, z.property⟩
      map_one' := Subtype.ext rfl
      map_mul' _ _ := Subtype.ext rfl
      continuous_toFun := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _ }
  have hRU : proCResidualCore (FiniteGroupClass.pGroup p) D ≤ (U : Subgroup D) := by
    intro d hd
    change arithmeticProPMk p D d.val ∈ H
    have hq : arithmeticProPMk p D d.val = 1 :=
      (QuotientGroup.eq_one_iff (N := arithmeticProPKernel p D) d.val).mpr ⟨d, hd, rfl⟩
    rw [hq]
    exact H.one_mem
  have hcore : proCResidualCore (FiniteGroupClass.pGroup p) (U : Subgroup D) =
      (proCResidualCore (FiniteGroupClass.pGroup p) D).comap (U : Subgroup D).subtype :=
    proCResidualCore_eq_comap_of_le (FiniteGroupClass.pGroup_fullFormation p)
      (U : Subgroup D) U.isClosed hRU
  apply le_antisymm
  · intro x hx
    have hxq : arithmeticProPMk p D x.val = 1 :=
      congrArg Subtype.val (show arithmeticProPCoverMap p π H x = 1 from hx)
    obtain ⟨d, hd, hdx⟩ :=
      (QuotientGroup.eq_one_iff (N := arithmeticProPKernel p D) x.val).mp hxq
    let z : (U : Subgroup D) := ⟨d, hRU hd⟩
    have hz : z ∈ proCResidualCore (FiniteGroupClass.pGroup p) (U : Subgroup D) :=
      hcore.ge hd
    have hez : e z ∈ proCResidualCore (FiniteGroupClass.pGroup p) K :=
      map_proCResidualCore_le_of_continuousMonoidHom (FiniteGroupClass.pGroup_hereditary p)
        e ⟨z, hz, rfl⟩
    refine ⟨e z, hez, ?_⟩
    exact Subtype.ext hdx
  · rintro x ⟨d, hd, rfl⟩
    apply Subtype.ext
    change arithmeticProPMk p D d.val.val = 1
    apply (QuotientGroup.eq_one_iff (N := arithmeticProPKernel p D) d.val.val).mpr
    exact ⟨i d,
      map_proCResidualCore_le_of_continuousMonoidHom (FiniteGroupClass.pGroup_hereditary p)
        i ⟨d, hd, rfl⟩, rfl⟩

/-- Reducing the original cover geometrically to pro-p gives precisely the
subgroup retained by the base's original geometric pro-p quotient. -/
def arithmeticProPCoverEquiv :
    ArithmeticProPQuotient p (arithmeticProPCoverBase p π H).toMonoidHom.ker ≃ₜ*
      (H : Subgroup (ArithmeticProPQuotient p π.toMonoidHom.ker)) := by
  let N := arithmeticProPKernel p (arithmeticProPCoverBase p π H).toMonoidHom.ker
  let f := arithmeticProPCoverMap p π H
  have hker : N = f.toMonoidHom.ker := (arithmeticProPCoverMap_ker p π H).symm
  let fbar := QuotientGroup.liftₜ N f hker.le
  have hinj : Function.Injective fbar :=
    (QuotientGroup.injective_lift_iff N f.toMonoidHom hker.le).mpr hker
  have hsurj : Function.Surjective f :=
    ContinuousMonoidHom.restrictPreimage_surjective (arithmeticProPMk p π.toMonoidHom.ker)
      (QuotientGroup.mk'_surjective (arithmeticProPKernel p π.toMonoidHom.ker))
        (H : Subgroup (ArithmeticProPQuotient p π.toMonoidHom.ker))
  exact ContinuousMulEquiv.ofBijectiveCompactToT2 fbar.toMonoidHom fbar.continuous
    ⟨hinj, QuotientGroup.lift_surjective_of_surjective N f.toMonoidHom hsurj hker.le⟩

/-- The pro-p cover comparison retains every original arithmetic representative. -/
theorem arithmeticProPCoverEquiv_apply_mk
    (x : (arithmeticProPCoverPreimage p π H : Subgroup P)) :
    arithmeticProPCoverEquiv p π H
        (arithmeticProPMk p (arithmeticProPCoverBase p π H).toMonoidHom.ker x) =
      arithmeticProPCoverMap p π H x := rfl

/-- The pro-p cover comparison is over the original arithmetic base. -/
theorem arithmeticProPCoverEquiv_over_base
    (x : ArithmeticProPQuotient p (arithmeticProPCoverBase p π H).toMonoidHom.ker) :
    arithmeticProPProjection p π (arithmeticProPCoverEquiv p π H x).val =
      arithmeticProPProjection p (arithmeticProPCoverBase p π H) x := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective
    (arithmeticProPKernel p (arithmeticProPCoverBase p π H).toMonoidHom.ker) x
  rfl

end ProCGroups.ProC
