/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Completion.ContinuousHom

/-!
# Open cores inside an open normal subgroup

Only extension closure is needed to show that an open subgroup of an
open normal subgroup stays open in the ambient group. Conjugation by
the ambient group gives a finite intersection on the normal subgroup.
-/

@[expose] public section

namespace ProCGroups

open FiniteGroupClass

universe u

variable {C : FiniteGroupClass.{u}} {G : Type u} [Group G]

/-- Membership in an extension-closed class for a quotient can be
checked along an intermediate normal subgroup. -/
theorem FiniteGroupClass.ExtensionClosed.quotient_mem (hE : C.ExtensionClosed)
    {K D : Subgroup G} [K.Normal] [D.Normal] (hle : K ≤ D)
    (hk : C (D ⧸ K.subgroupOf D)) (hd : C (G ⧸ D)) : C (G ⧸ K) := by
  let q := (QuotientGroup.mk' K).comp D.subtype
  have hker : q.ker = K.subgroupOf D := by
    ext x
    exact QuotientGroup.eq_one_iff (x : G)
  have he : C q.range := by
    apply C.mem_of_mulEquiv (QuotientGroup.quotientKerEquivRange q)
    exact C.mem_of_mulEquiv (QuotientGroup.quotientMulEquivOfEq hker.symm) hk
  rw [show q.range = D.map (QuotientGroup.mk' K) from
    (MonoidHom.range_comp _ _).trans (congrArg (Subgroup.map _) D.range_subtype)] at he
  exact hE _ he (C.mem_of_mulEquiv
    (QuotientGroup.quotientQuotientEquivQuotient K D hle).symm hd)

namespace Completion

/-- The core in the ambient group of a normal subgroup of `D`, viewed
inside `D`, is the intersection of its conjugates indexed by `G / D`. -/
theorem normalCore_subgroupOf_eq_iInter (D : Subgroup G) [D.Normal] (N : Subgroup D)
    [N.Normal] :
    (((N.map D.subtype).normalCore.subgroupOf D) : Set D) =
      ⋂ a : G ⧸ D, (MulAut.conjNormal a.out : MulAut D) ⁻¹' (N : Set D) := by
  ext x
  rw [Set.mem_iInter]
  constructor
  · intro hx a
    obtain ⟨y, hy, he⟩ := hx a.out
    have h : y = (MulAut.conjNormal a.out : MulAut D) x :=
      Subtype.ext (he.trans (MulAut.conjNormal_apply _ _).symm)
    rwa [Set.mem_preimage, ← h]
  · intro hx g
    let a : G ⧸ D := g
    let d : D := ⟨g / a.out, QuotientGroup.eq_iff_div_mem.mp a.out_eq.symm⟩
    have he : g = (d : G) * a.out := (div_mul_cancel g _).symm
    refine ⟨(MulAut.conjNormal g : MulAut D) x, ?_, MulAut.conjNormal_apply _ _⟩
    rw [he, map_mul, MulAut.mul_apply, MulAut.conjNormal_val, MulAut.conj_apply]
    exact Subgroup.Normal.conj_mem _ (hx a) d

/-- For an extension-closed formation, an admissible normal subgroup
of an open normal subgroup has admissible core in the ambient group. -/
theorem quotient_core_mem_of_normal (hC : C.Formation) (hE : C.ExtensionClosed)
    {D : Subgroup G} [D.Normal] (hd : C (G ⧸ D)) {N : Subgroup D} [N.Normal]
    (hn : C (D ⧸ N)) : C (G ⧸ (N.map D.subtype).normalCore) := by
  let := proCTopology hC D
  have : Finite (G ⧸ D) := C.finite hd
  apply hE.quotient_mem ((N.map D.subtype).normalCore_le.trans
    (Subgroup.map_subtype_le N)) _ hd
  apply (hC.isOpenSubgroup_iff_of_normal _).mp
  apply (isOpen_proCTopology_iff hC _).mp
  rw [normalCore_subgroupOf_eq_iInter]
  apply isOpen_iInter_of_finite
  intro a
  let e := (MulAut.conjNormal a.out : MulAut D)
  have he : Continuous e := continuous_of_surjective hC (f := e.toMonoidHom) e.surjective
  exact ((isOpen_proCTopology_iff hC N).mpr ⟨N, ⟨inferInstance, hn⟩, le_rfl⟩).preimage he

end Completion

end ProCGroups
