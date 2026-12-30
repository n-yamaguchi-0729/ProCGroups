/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.ProC.Quotients.ClosedSubgroupNeighborhoods
public import Nyll.ProCGroups.ProC.OpenNormalSubgroups.Basic
public import Nyll.ProCGroups.Topologies.ContinuousMulEquiv

/-! # Compatible open sections of finite arithmetic cover extensions -/

@[expose] public section

noncomputable section

namespace ProCGroups.ProC

universe u v w

variable {P : Type u} {Q : Type v} {Γ : Type w}
  [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
  [CompactSpace P] [T2Space P] [TotallyDisconnectedSpace P]
  [Group Q] [TopologicalSpace Q]
  [Group Γ] [TopologicalSpace Γ] [T2Space Γ]

/-- A finite arithmetic kernel is disjoint from some open normal subgroup. -/
theorem exists_openNormalSubgroup_disjoint_finite_ker
    (p : P →ₜ* Γ) [Finite p.toMonoidHom.ker] :
    ∃ U : OpenNormalSubgroup P, Disjoint (U : Subgroup P) p.toMonoidHom.ker := by
  let D : ClosedSubgroup P := ⟨p.toMonoidHom.ker, ContinuousMonoidHom.isClosed_ker p⟩
  let : Finite D := inferInstanceAs (Finite p.toMonoidHom.ker)
  let : DiscreteTopology D := Finite.instDiscreteTopology
  let V : OpenSubgroup D := ⟨⊥, isOpen_discrete _⟩
  obtain ⟨U, hU⟩ := exists_openNormalSubgroup_inter_closedSubgroup_le D V
  refine ⟨U, disjoint_iff_inf_le.mpr ?_⟩
  intro x hx
  let z : D := ⟨x, hx.2⟩
  have hz : z ∈ (OpenNormalSubgroup.comap D.toSubgroup.subtype continuous_subtypeVal U :
      Subgroup D) := hx.1
  have hz' : z ∈ (⊥ : Subgroup D) := hU hz
  exact Subgroup.mem_bot.mpr (congrArg Subtype.val (Subgroup.mem_bot.mp hz'))

/-- The sections for paired arithmetic finite-deck quotients can be chosen
over the same open normal subgroup of the original base. -/
theorem exists_matchedOpenNormalCoverSections
    (p : P →ₜ* Γ) (q : Q →ₜ* Γ) (hp : Function.Surjective p)
    [Finite p.toMonoidHom.ker] (e : P ≃ₜ* Q) (he : ∀ a, q (e a) = p a) :
    ∃ (U : OpenNormalSubgroup P) (V : OpenNormalSubgroup Q) (D : OpenNormalSubgroup Γ),
      (V : Subgroup Q) = (U : Subgroup P).map e.toMonoidHom ∧
      (U : Subgroup P).map p.toMonoidHom = (D : Subgroup Γ) ∧
      (V : Subgroup Q).map q.toMonoidHom = (D : Subgroup Γ) ∧
      Disjoint (U : Subgroup P) p.toMonoidHom.ker ∧
      Disjoint (V : Subgroup Q) q.toMonoidHom.ker := by
  obtain ⟨U, hu⟩ := exists_openNormalSubgroup_disjoint_finite_ker p
  let V := OpenNormalSubgroup.map (ContinuousMonoidHom.ofClass e)
    e.toHomeomorph.isOpenMap e.surjective U
  let D := OpenNormalSubgroup.map p
    (ProCGroups.ContinuousMonoidHom.isOpenMap_of_surjective_compact_t2 p hp) hp U
  have hcomp : q.toMonoidHom.comp e.toMonoidHom = p.toMonoidHom := MonoidHom.ext he
  refine ⟨U, V, D, rfl, rfl, ?_, hu, ?_⟩
  · change ((U : Subgroup P).map e.toMonoidHom).map q.toMonoidHom =
      (U : Subgroup P).map p.toMonoidHom
    rw [Subgroup.map_map, hcomp]
  · apply disjoint_iff_inf_le.mpr
    intro x hx
    obtain ⟨y, hy, rfl⟩ := (show x ∈ (U : Subgroup P).map e.toMonoidHom from hx.1)
    have hq : q (e y) = 1 := hx.2
    have hp' : y ∈ p.toMonoidHom.ker := (he y).symm.trans hq
    have hy' : y = 1 := Subgroup.mem_bot.mp (hu.le_bot ⟨hy, hp'⟩)
    exact Subgroup.mem_bot.mpr (by rw [hy', map_one])

section IntermediateCovers

variable (p : P →ₜ* Γ) (U : OpenNormalSubgroup P)

/-- The geometric subgroup of an open arithmetic section. -/
def geometricCoverOpenNormal : OpenNormalSubgroup p.toMonoidHom.ker :=
  OpenNormalSubgroup.comap p.toMonoidHom.ker.subtype continuous_subtypeVal U

/-- The open arithmetic subgroup for an intermediate geometric cover. -/
def intermediateCoverOpenSubgroup (H : Subgroup p.toMonoidHom.ker) : OpenSubgroup P where
  toSubgroup := (U : Subgroup P) ⊔ H.map p.toMonoidHom.ker.subtype
  isOpen' := Subgroup.isOpen_mono le_sup_left U.isOpen'

omit [CompactSpace P] [T2Space P] [TotallyDisconnectedSpace P] [T2Space Γ] in
/-- All intermediate arithmetic covers are over the same open subgroup of the base. -/
theorem intermediateCoverOpenSubgroup_map (H : Subgroup p.toMonoidHom.ker) :
    (intermediateCoverOpenSubgroup p U H : Subgroup P).map p.toMonoidHom =
      (U : Subgroup P).map p.toMonoidHom := by
  change ((U : Subgroup P) ⊔ H.map p.toMonoidHom.ker.subtype).map p.toMonoidHom = _
  rw [Subgroup.map_sup, Subgroup.map_map]
  have h : p.toMonoidHom.comp p.toMonoidHom.ker.subtype = 1 :=
    MonoidHom.ext fun x => x.property
  rw [h, Subgroup.map_one_eq_bot, sup_bot_eq]

omit [CompactSpace P] [T2Space P] [TotallyDisconnectedSpace P] [T2Space Γ] in
/-- The geometric part of the intermediate arithmetic cover is exactly the
specified subgroup when it contains the geometric kernel of the section. -/
theorem intermediateCoverOpenSubgroup_geometric (H : Subgroup p.toMonoidHom.ker)
    (hH : (geometricCoverOpenNormal p U : Subgroup p.toMonoidHom.ker) ≤ H) :
    (intermediateCoverOpenSubgroup p U H : Subgroup P).comap p.toMonoidHom.ker.subtype = H := by
  ext x
  constructor
  · intro hx
    change x.val ∈ (U : Subgroup P) ⊔ H.map p.toMonoidHom.ker.subtype at hx
    obtain ⟨a, ha, b, ⟨y, hy, rfl⟩, hab⟩ := Subgroup.mem_sup_of_normal_left.mp hx
    have hpa : p a = 1 := by
      have he := congrArg p hab
      change p (a * y.val) = p x.val at he
      rwa [map_mul, show p y.val = 1 from y.property, mul_one,
        show p x.val = 1 from x.property] at he
    let d : p.toMonoidHom.ker := ⟨a, hpa⟩
    have hd : d ∈ H := hH ha
    have he : d * y = x := Subtype.ext hab
    exact he ▸ H.mul_mem hd hy
  · intro hx
    exact Subgroup.mem_sup_right ⟨x, hx, rfl⟩

omit [CompactSpace P] [T2Space P] [TotallyDisconnectedSpace P] [T2Space Γ] in
/-- Taking the subgroup for an intermediate cover commutes with transport of
both its arithmetic section and its geometric subgroup. -/
theorem intermediateCover_subgroup_map_equiv
    (e : P ≃ₜ* Q) (H : Subgroup p.toMonoidHom.ker) :
    (intermediateCoverOpenSubgroup p U H : Subgroup P).map e.toMonoidHom =
      (OpenNormalSubgroup.map (ContinuousMonoidHom.ofClass e)
        e.toHomeomorph.isOpenMap e.surjective U :
          Subgroup Q) ⊔
        (H.map (MonoidHom.subgroupMap e.toMonoidHom p.toMonoidHom.ker)).map
          ((p.toMonoidHom.ker.map e.toMonoidHom).subtype) := by
  change ((U : Subgroup P) ⊔ H.map p.toMonoidHom.ker.subtype).map e.toMonoidHom = _
  rw [Subgroup.map_sup, Subgroup.map_map, Subgroup.map_map]
  rfl

end IntermediateCovers

end ProCGroups.ProC
