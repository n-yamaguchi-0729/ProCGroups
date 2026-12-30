/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Topologies.ProfiniteContinuousAutomorphisms
public import Nyll.ProCGroups.Topologies.ContinuousQuotientEquiv

/-! # Invariance of the finite-quotient outer topology under continuous isomorphism -/

@[expose] public section

noncomputable section

namespace ProCGroups.ContinuousAut

universe u v

variable {G : Type u} {H : Type v}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

/-- Conjugation by a continuous group equivalence identifies the continuous
automorphisms of the two groups. -/
def congr (e : G ≃ₜ* H) : ContinuousAut G ≃* ContinuousAut H where
  toFun f := ofContinuousMulEquiv (e.symm.trans ((toContinuousMulEquiv f).trans e))
  invFun f := ofContinuousMulEquiv (e.trans ((toContinuousMulEquiv f).trans e.symm))
  left_inv f := Subtype.ext ((MulAut.congr e.toMulEquiv).symm_apply_apply f.val)
  right_inv f := Subtype.ext ((MulAut.congr e.toMulEquiv).apply_symm_apply f.val)
  map_mul' f g := Subtype.ext (map_mul (MulAut.congr e.toMulEquiv) f.val g.val)

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
private theorem characteristicOpenNormal_comap (e : G ≃ₜ* H) (N : CharacteristicOpenNormal H) :
    (OpenNormalSubgroup.comap e.toMulEquiv.toMonoidHom e.continuous
      N.val).toSubgroup.TopologicallyCharacteristic := by
  refine ⟨fun f => ?_⟩
  ext x
  change e (f x) ∈ N.val.toSubgroup ↔ e x ∈ N.val.toSubgroup
  have h : N.val.toSubgroup.comap
      (e.symm.trans (f.trans e)).toMulEquiv.toMonoidHom = N.val.toSubgroup :=
    N.property.comap_eq _
  have hx := SetLike.ext_iff.mp h (e x)
  change e (f (e.symm (e x))) ∈ N.val.toSubgroup ↔ e x ∈ N.val.toSubgroup at hx
  rw [e.symm_apply_apply] at hx
  exact hx

local instance transportedAutTopology (J : Type*) [Group J] : TopologicalSpace (MulAut J) := ⊥

local instance transportedAutDiscrete (J : Type*) [Group J] : DiscreteTopology (MulAut J) := ⟨rfl⟩

/-- Conjugation by a continuous group equivalence is continuous for the
finite characteristic quotient topology. -/
theorem continuous_congr (e : G ≃ₜ* H) : Continuous (congr e) := by
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro N
  let N' : CharacteristicOpenNormal G :=
    ⟨OpenNormalSubgroup.comap e.toMulEquiv.toMonoidHom e.continuous N.val,
      characteristicOpenNormal_comap e N⟩
  let F : characteristicQuotient G N' ≃* characteristicQuotient H N :=
    QuotientGroup.congr N'.val.toSubgroup N.val.toSubgroup e.toMulEquiv
      (Subgroup.map_comap_eq_self_of_surjective e.surjective N.val.toSubgroup)
  have h (f : ContinuousAut G) :
      characteristicCoordinates H (congr e f) N =
        MulAut.congr F (characteristicCoordinates G f N') := by
    apply MulEquiv.ext
    intro q
    obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective N'.val.toSubgroup (F.symm q)
    have hq : q = F (QuotientGroup.mk' N'.val.toSubgroup g) :=
      (F.apply_symm_apply q).symm.trans (congrArg F hg.symm)
    rw [hq]
    change QuotientGroup.mk' N.val.toSubgroup (e (f.val (e.symm (e g)))) =
      F ((characteristicCoordinates G f N') (F.symm (F (QuotientGroup.mk' N'.val.toSubgroup g))))
    rw [e.symm_apply_apply, F.symm_apply_apply]
    rfl
  have hcont : Continuous (MulAut.congr F) := continuous_of_discreteTopology
  exact (hcont.comp (continuous_characteristicCoordinate G N')).congr (fun f => (h f).symm)

/-- The conjugation comparison on automorphisms is a continuous equivalence. -/
def congrContinuous (e : G ≃ₜ* H) : ContinuousAut G ≃ₜ* ContinuousAut H where
  toMulEquiv := congr e
  continuous_toFun := continuous_congr e
  continuous_invFun := continuous_congr e.symm

/-- Transport to an isomorphic profinite group identifies its outer
automorphisms and the finite-quotient topologies. -/
def outerCongr (e : G ≃ₜ* H) : Outer G ≃ₜ* Outer H := by
  let E := congrContinuous e
  refine ProCGroups.QuotientGroup.congrₜ (innerSubgroup G) (innerSubgroup H) E ?_
  apply le_antisymm
  · rintro f ⟨g, ⟨x, hx⟩, rfl⟩
    refine ⟨e x, ?_⟩
    apply MulEquiv.ext
    intro y
    change MulAut.conj x = g.val at hx
    change e x * y * (e x)⁻¹ = e (g.val (e.symm y))
    rw [← hx, MulAut.conj_apply, map_mul, map_mul, map_inv, e.apply_symm_apply]
  · rintro f ⟨x, hx⟩
    let g := E.symm f
    refine ⟨g, ⟨e.symm x, ?_⟩, E.apply_symm_apply f⟩
    apply MulEquiv.ext
    intro y
    change MulAut.conj x = f.val at hx
    change e.symm x * y * (e.symm x)⁻¹ = e.symm (f.val (e y))
    rw [← hx, MulAut.conj_apply, map_mul, map_mul, map_inv, e.symm_apply_apply]

/-- A class is transported by conjugating its original representative. -/
theorem outerCongr_mk (e : G ≃ₜ* H) (f : ContinuousAut G) :
    outerCongr e (QuotientGroup.mk' (innerSubgroup G) f) =
      QuotientGroup.mk' (innerSubgroup H) (congr e f) := rfl

/-- The centralizer condition transports to the corresponding open subgroup
of an isomorphic group. -/
theorem commute_outerCongr_comap_symm
    (e : G ≃ₜ* H) (U : OpenSubgroup (Outer G)) (z : Outer G)
    (hz : ∀ a ∈ U, Commute a z) :
    ∀ b ∈ U.comap (outerCongr e).symm.toMonoidHom (outerCongr e).symm.continuous,
      Commute b (outerCongr e z) := by
  intro b hb
  let E := outerCongr e
  have hb' : E.symm b ∈ U := hb
  have h := (hz _ hb').map E
  rw [E.apply_symm_apply] at h
  exact h

end ProCGroups.ContinuousAut
