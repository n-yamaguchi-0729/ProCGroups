/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Profinite.FixedPointFreeQuotients
public import Nyll.ProCGroups.ProC.InverseLimits.FiniteQuotients
public import Nyll.ProCGroups.ProC.OpenNormalSubgroups.LimitPresentation
public import Nyll.ProCGroups.InverseSystems.CofinalGroups

/-!
# Presenting profinite Frobenius groups by finite Frobenius groups

We use all the open normal subgroups strictly below the normal complement.
Every quotient in this family contains an isomorphic copy of the same
isolated Hall subgroup.
-/

@[expose] public section

namespace ProCGroups

open ProC ProC.OpenNormalSubgroup FiniteGroupClass InverseSystems

universe u

/-- A topological group presentation over a nonempty directed preorder
with finite discrete Frobenius stages and surjective transition maps. -/
def HasFiniteFrobeniusPresentation (G : Type u) [Group G] [TopologicalSpace G] : Prop :=
  ∃ (I : Type u) (_ : Preorder I) (_ : Nonempty I)
    (S : InverseSystems.InverseSystem.{u, u} (I := I))
    (_ : ∀ i, Group (S.X i)) (_ : IsGroupSystem S),
    Directed (· ≤ ·) (id : I → I) ∧ (∀ i, Finite (S.X i)) ∧
    (∀ i, DiscreteTopology (S.X i)) ∧ (∀ i, ∃ H : Subgroup (S.X i), IsIsolatedSubgroup H) ∧
    (∀ {i j : I} (h : i ≤ j), Function.Surjective (S.map h)) ∧
    Nonempty (G ≃ₜ* S.inverseLimit)

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  {H K : Subgroup G} {σ : Set ℕ}

/-- **Ribes–Zalesskii, Lemma 4.6.5(b).** Every open normal subgroup
strictly inside the kernel gives a Frobenius quotient, preserving the
complement and the semidirect product. -/
theorem IsIsolatedSubgroup.quotient_of_lt_kernel [K.Normal] (h : IsIsolatedSubgroup H)
    (hh : IsProfiniteHall σ H) (hk : IsProfiniteHall σᶜ K)
    {U : OpenNormalSubgroup G} (hu : (U : Subgroup G) < K) :
    IsIsolatedSubgroup (H.map (quotientProj U).toMonoidHom) ∧
    Function.Injective (fun a : H ↦ quotientProj U a.val) ∧
    (K.map (quotientProj U).toMonoidHom).IsComplement'
      (H.map (quotientProj U).toMonoidHom) := by
  have hc := (hh.isComplement hk).symm
  have hp := (hk.map_complement_ne_top_iff hh.isClosed hc U).mpr hu.not_ge
  exact ⟨h.map_of_ne_top hh _ (quotientProj_surjective U) hp,
    h.injective_of_map_ne_top hh _ (quotientProj_surjective U) hp,
    hk.complement_image hh.isClosed hc U⟩

/-- Open normal subgroups strictly below a nontrivial open normal subgroup
are cofinal in the inverse system of all finite quotients. -/
theorem cofinal_strict_openNormalSubgroups [hn : K.Normal]
    (ho : IsOpen (K : Set G)) (hb : K ≠ ⊥) :
    ∀ i : OrderDual (OpenNormalSubgroupInClass allFinite G),
      ∃ t : {j : OrderDual (OpenNormalSubgroupInClass allFinite G) |
        ((OrderDual.ofDual j).val : Subgroup G) < K}, i ≤ t.val := by
  obtain ⟨k, hn'⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hb
  obtain ⟨U, hu⟩ := not_forall.mp (mt eq_of_forall_quotientProj_eq
    (show k.val ≠ 1 from fun he ↦ hn' (Subtype.ext he)))
  let V : OpenNormalSubgroup G := ⟨⟨K, ho⟩, hn⟩
  intro i
  let W := openNormalSubgroup_inf (OrderDual.ofDual i).val (openNormalSubgroup_inf U V)
  refine ⟨⟨OrderDual.toDual (OpenNormalSubgroupInClass.of_allFinite W), ?_⟩, ?_⟩
  · change (W : Subgroup G) < K
    refine lt_of_le_not_ge (fun _ ha ↦ ha.2.2) fun he ↦ hu ?_
    exact (quotientProj_eq_one_iff.mpr (he k.property).2.1).trans (map_one _).symm
  · exact fun _ ha ↦ ha.1

/-- **Ribes–Zalesskii, Theorem 4.6.9(a ⇒ c).** Restricting the usual
quotient system to the open normal subgroups strictly inside the kernel
presents the given profinite group as a limit of finite Frobenius groups. -/
theorem IsProfiniteFrobenius.presentation (h : IsProfiniteFrobenius G) :
    HasFiniteFrobeniusPresentation G := by
  obtain ⟨σ, H, hh, hi⟩ := h
  obtain ⟨K, hn, hk⟩ := hi.exists_normal_hall hh
  have := hi.finite_of_hall hh
  have : K.FiniteIndex := ⟨by rw [(hh.isComplement hk).index_eq_card]; exact Nat.card_pos.ne'⟩
  have hb : K ≠ ⊥ := by
    rintro rfl
    exact hi.ne_top (Subgroup.isComplement'_bot_right.mp (hh.isComplement hk))
  let T : Set (OrderDual (OpenNormalSubgroupInClass allFinite G)) :=
    {j | ((OrderDual.ofDual j).val : Subgroup G) < K}
  have ht := cofinal_strict_openNormalSubgroups (K.isOpen_of_isClosed_of_finiteIndex hk.isClosed) hb
  have hd := directed_openNormalSubgroupInClass (G := G) allFinite_formation
  let S := openNormalSubgroupInClassSystem allFinite G
  obtain ⟨i⟩ := HasOpenNormalBasisInClass.openNormalSubgroupInClass_nonempty
    (hasOpenNormalBasisInClass_allFinite (G := G))
  obtain ⟨j, _⟩ := ht (OrderDual.toDual i)
  refine ⟨T, inferInstance, ⟨j⟩, S.restrict T, inferInstance, inferInstance,
    InverseSystems.InverseSystem.directed_subtype_of_cofinal T hd ht, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun t ↦ openNormalSubgroup_finiteQuotient (OrderDual.ofDual t.val).val
  · exact fun t ↦ QuotientGroup.discreteTopology
      (openNormalSubgroup_isOpen (OrderDual.ofDual t.val).val)
  · exact fun t ↦ ⟨_, (hi.quotient_of_lt_kernel hh hk (U := (OrderDual.ofDual t.val).val)
      t.property).1⟩
  · exact fun {a b} hab ↦ OpenNormalSubgroupInClass.map_surjective
      (U := OrderDual.ofDual a.val) (V := OrderDual.ofDual b.val) hab
  · exact ⟨(HasOpenNormalBasisInClass.openNormalSubgroupInClassMulEquivInverseLimit
      allFinite_formation hasOpenNormalBasisInClass_allFinite).trans
        (S.continuousMulEquiv_restrict_cofinal T hd ht)⟩

end ProCGroups
