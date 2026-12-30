/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Profinite.FrobeniusPresentation
public import Nyll.ProCGroups.Profinite.FrobeniusQuotientCriterion
public import Nyll.ProCGroups.Profinite.HallLimits

/-!
# The inverse-limit criterion for profinite Frobenius groups

An arbitrary directed surjective presentation by finite Frobenius
groups gives a cofinal family of Frobenius quotients. No choice of
compatible complements or kernels is part of the presentation.
-/

@[expose] public section

namespace ProCGroups

open ProC.OpenNormalSubgroup InverseSystems

universe u v w

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G]

/-- A surjective inverse limit of finite Frobenius groups has cofinally
many finite Frobenius quotients. The index, stage groups and ambient
group may be in different universes. -/
theorem cofinal_frobenius_quotients_of_inverseLimit {I : Type v} [Preorder I] [Nonempty I]
    (S : InverseSystems.InverseSystem.{v, w} (I := I)) [∀ i, Group (S.X i)]
    [IsGroupSystem S] [∀ i, Finite (S.X i)] [∀ i, DiscreteTopology (S.X i)]
    (hd : Directed (· ≤ ·) (id : I → I))
    (hf : ∀ i, ∃ H : Subgroup (S.X i), IsIsolatedSubgroup H)
    (hs : ∀ {i j : I} (h : i ≤ j), Function.Surjective (S.map h))
    (e : G ≃ₜ* S.inverseLimit) : HasCofinalFrobeniusQuotients G := by
  intro W
  have (i : I) : IsTopologicalGroup (S.X i) := inferInstance
  let β := (quotientProj W).toMonoidHom.comp e.symm.toMulEquiv.toMonoidHom
  obtain ⟨i, f, _, he⟩ := S.factors_through_projection_finite_group_hom hd β
    ((quotientProj W).continuous.comp e.symm.continuous)
  let π : G →ₜ* S.X i := ⟨(projectionHom S i).comp e.toMulEquiv.toMonoidHom,
    (S.continuous_projection i).comp e.continuous⟩
  have hπ : Function.Surjective π := (S.surjective_π hd hs i).comp e.surjective
  let V := ProC.OpenNormalSubgroup.ker π
  have hv : V ≤ W := by
    intro x hx
    have he' : quotientProj W (e.symm (e x)) = f (π x) := congrFun he (e x)
    rw [e.symm_apply_apply, show π x = 1 from hx, map_one] at he'
    exact quotientProj_eq_one_iff.mp he'
  obtain ⟨H, hi⟩ := hf i
  let φ := QuotientGroup.quotientKerEquivOfSurjective π.toMonoidHom hπ
  exact ⟨V, hv, _, hi.map_equiv φ.symm⟩

/-- A presentation by finite Frobenius groups gives a cofinal system
of open normal subgroups with Frobenius quotients. -/
theorem HasFiniteFrobeniusPresentation.cofinal (h : HasFiniteFrobeniusPresentation G) :
    HasCofinalFrobeniusQuotients G := by
  obtain ⟨I, _, _, S, _, _, hd, _, _, hf, hs, ⟨e⟩⟩ := h
  exact cofinal_frobenius_quotients_of_inverseLimit S hd hf hs e

variable [T2Space G] [TotallyDisconnectedSpace G]

/-- A profinite group is Frobenius exactly when its Frobenius quotients
are cofinal among its finite quotients. -/
theorem isProfiniteFrobenius_iff_cofinal :
    IsProfiniteFrobenius G ↔ HasCofinalFrobeniusQuotients G :=
  ⟨fun h ↦ h.presentation.cofinal, HasCofinalFrobeniusQuotients.isProfiniteFrobenius⟩

/-- **Ribes–Zalesskii, Theorem 4.6.9(a,c).** A profinite group is
Frobenius if and only if it is an inverse limit of a surjective inverse
system of finite Frobenius groups. -/
theorem isProfiniteFrobenius_iff_inverseLimit :
    IsProfiniteFrobenius G ↔ HasFiniteFrobeniusPresentation G :=
  ⟨IsProfiniteFrobenius.presentation, fun h ↦ h.cofinal.isProfiniteFrobenius⟩

end ProCGroups
