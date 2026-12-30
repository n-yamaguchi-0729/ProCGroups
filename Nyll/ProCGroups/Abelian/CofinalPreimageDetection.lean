/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.ConstantAbelianizationDetection
public import Nyll.ProCGroups.ProC.OpenNormalSubgroups.Separation
public import Nyll.ProCGroups.Topologies.ContinuousMonoidHom

/-! # Detection by abelianizations of cofinal arithmetic preimages -/

public section

open scoped IsMulCommutative

namespace ProCGroups.Abelian

universe u v w

section CofinalSubgroups

open ProCGroups.ProC

variable {Q : Type v} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
  [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
  {Γ : Type w} [Group Γ] [TopologicalSpace Γ] [T2Space Γ]

/-- The actual preimage abelianizations of a cofinal family of closed
arithmetic subgroups jointly separate the original commutative kernel.
No section of the projection is needed.
For each original finite quotient, a sufficiently small arithmetic subgroup
has image inside the original geometric image, which is already abelian. -/
theorem kernel_eq_of_cofinalPreimageAbelianizations
    (π' : Q →ₜ* Γ) [IsMulCommutative π'.toMonoidHom.ker]
    (hπ' : Function.Surjective π')
    {ι : Type*} (H : ι → ClosedSubgroup Γ)
    (hcofinal : ∀ U : OpenNormalSubgroup Γ, ∃ i, (H i).toSubgroup ≤ (U : Subgroup Γ))
    (a b : π'.toMonoidHom.ker)
    (hab : ∀ i : ι,
      TopologicalAbelianization.mk ((H i).toSubgroup.comap π'.toMonoidHom)
          (arithmeticKernelIntoPreimage π' (H i) a) =
        TopologicalAbelianization.mk ((H i).toSubgroup.comap π'.toMonoidHom)
          (arithmeticKernelIntoPreimage π' (H i) b)) : a = b := by
  apply Subtype.ext
  apply OpenNormalSubgroup.eq_of_forall_quotientProj_eq
  intro N
  let U := OpenNormalSubgroup.map π'
    (ProCGroups.ContinuousMonoidHom.isOpenMap_of_surjective_compact_t2 π' hπ') hπ' N
  obtain ⟨i, hi⟩ := hcofinal U
  let q := OpenNormalSubgroup.quotientProj N
  let A := π'.toMonoidHom.ker
  let B := A.map q.toMonoidHom
  have : IsMulCommutative B := inferInstance
  let E := (H i).toSubgroup.comap π'.toMonoidHom
  have hmem (x : E) : q x.val ∈ B := by
    have hx : π' x.val ∈ (N : Subgroup Q).map π'.toMonoidHom := hi x.property
    obtain ⟨n, hn, hnx⟩ := hx
    change π' n = π' x.val at hnx
    have hb : x.val / n ∈ A := by
      change π' (x.val / n) = 1
      rw [map_div, hnx, div_self']
    have hnq : q n = 1 := (QuotientGroup.eq_one_iff n).mpr hn
    refine ⟨x.val / n, hb, ?_⟩
    change q (x.val / n) = q x.val
    rw [map_div, hnq, div_one]
  let r : E →ₜ* B :=
    { toMonoidHom :=
        { toFun := fun x => ⟨q x.val, hmem x⟩
          map_one' := Subtype.ext q.map_one
          map_mul' := fun x y => Subtype.ext (q.map_mul x.val y.val) }
      continuous_toFun := (q.continuous.comp continuous_subtypeVal).subtype_mk hmem }
  have h := congrArg (TopologicalAbelianization.lift r) (hab i)
  rw [TopologicalAbelianization.lift_apply_mk,
    TopologicalAbelianization.lift_apply_mk] at h
  exact congrArg Subtype.val h

/-- Agreement on geometric classes in cofinal actual preimage
abelianizations determines the full geometric map. Only the target
projection is required to be surjective; no splitting is supplied. -/
theorem markedHoms_geometric_eq_of_cofinalSubgroupKernelAbelianizations
    {P : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    (π : P →ₜ* Γ) (π' : Q →ₜ* Γ) [IsMulCommutative π'.toMonoidHom.ker]
    (hπ' : Function.Surjective π')
    (f g : P →ₜ* Q) (hf : ∀ x, π' (f x) = π x) (hg : ∀ x, π' (g x) = π x)
    {ι : Type*} (H : ι → ClosedSubgroup Γ)
    (hcofinal : ∀ U : OpenNormalSubgroup Γ, ∃ i, (H i).toSubgroup ≤ (U : Subgroup Γ))
    (hab : ∀ (i : ι) (a : π.toMonoidHom.ker),
      TopologicalAbelianization.mk ((H i).toSubgroup.comap π'.toMonoidHom)
          (arithmeticPreimageMap π π' (H i) f hf (arithmeticKernelIntoPreimage π (H i) a)) =
        TopologicalAbelianization.mk ((H i).toSubgroup.comap π'.toMonoidHom)
          (arithmeticPreimageMap π π' (H i) g hg
            (arithmeticKernelIntoPreimage π (H i) a))) :
    ∀ a : π.toMonoidHom.ker, f a.val = g a.val := by
  intro a
  let fa : π'.toMonoidHom.ker := ⟨f a.val, (hf a.val).trans a.property⟩
  let ga : π'.toMonoidHom.ker := ⟨g a.val, (hg a.val).trans a.property⟩
  exact congrArg Subtype.val
    (kernel_eq_of_cofinalPreimageAbelianizations π' hπ' H hcofinal fa ga (fun i => hab i a))

end CofinalSubgroups

end ProCGroups.Abelian
