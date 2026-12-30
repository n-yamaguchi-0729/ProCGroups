/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ProCGroups.Abelian.AbelianModPowerDetection
public import Nyll.ProCGroups.Abelian.AbelianModPowerAction

/-! # Comparing two realizations of a geometric subgroup -/

public section

universe u v w

namespace ProCGroups.Abelian

variable {K : Type u} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    {L : Type v} [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
    {G : Type w} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

omit [IsTopologicalGroup K] [IsTopologicalGroup L] [IsTopologicalGroup G] in
/-- If the image contains the kernel and projects onto the quotient, it
is the entire group. -/
theorem surjective_of_comp_surjective_of_ker_le_range
    (a : K →ₜ* G) (p : G →ₜ* L) (hp : Function.Surjective (p.comp a))
    (hi : p.toMonoidHom.ker ≤ a.toMonoidHom.range) : Function.Surjective a := by
  intro g
  obtain ⟨x, hx⟩ := hp (p g)
  have h : g / a x ∈ p.toMonoidHom.ker := by
    change p (a x) = p g at hx
    change p (g / a x) = 1
    rw [map_div, hx, div_self']
  obtain ⟨y, hy⟩ := hi h
  change a y = g / a x at hy
  exact ⟨y * x, by rw [map_mul, hy, div_mul_cancel]⟩

omit [IsTopologicalGroup K] [IsTopologicalGroup L] [IsTopologicalGroup G] in
/-- Compare maps with identical image in a Hausdorff group when the
second one embeds a compact group. -/
theorem exists_surjective_comparison_of_range_eq [CompactSpace L] [T2Space G]
    (i : K →ₜ* G) (j : L →ₜ* G) (hj : Function.Injective j)
    (hr : i.toMonoidHom.range = j.toMonoidHom.range) :
    ∃ a : K →ₜ* L, Function.Surjective a ∧ ∀ x, j (a x) = i x := by
  let H := j.toMonoidHom.range
  let e : L ≃ₜ* H := ProCGroups.ContinuousMulEquiv.ofBijectiveCompactToT2
    j.toMonoidHom.rangeRestrict (j.continuous.subtype_mk _)
    ⟨fun _ _ h ↦ hj (congrArg Subtype.val h), j.toMonoidHom.rangeRestrict_surjective⟩
  have hi (x : K) : i x ∈ H := by
    unfold H
    rw [← hr]
    exact ⟨x, rfl⟩
  let u : K →ₜ* H := ⟨i.toMonoidHom.codRestrict H hi, i.continuous.subtype_mk hi⟩
  let a := (ContinuousMonoidHom.ofClass e.symm).comp u
  have ha (x : K) : j (a x) = i x := congrArg Subtype.val (e.apply_symm_apply (u x))
  refine ⟨a, ?_, ha⟩
  intro y
  have hy : j y ∈ i.toMonoidHom.range := by rw [hr]; exact ⟨y, rfl⟩
  obtain ⟨x, hx⟩ := hy
  exact ⟨x, hj ((ha x).trans hx)⟩

omit [IsTopologicalGroup G] in
/-- A common kernel test modulo `ℓ` suffices to identify all power
quotients, even if the two original groups need not be isomorphic. -/
theorem exists_power_comparison_of_range_eq
    [CompactSpace K] [T2Space K] [TotallyDisconnectedSpace K]
    [CompactSpace L] [T2Space L] [T2Space G]
    (i : K →ₜ* G) (j : L →ₜ* G) (hj : Function.Injective j)
    (hr : i.toMonoidHom.range = j.toMonoidHom.range)
    (ℓ : ℕ) (hi : ∀ x : K, i x = 1 → abelianModPowerMk K ℓ x = 1)
    (ht : ∀ y : TopologicalAbelianization L, y ^ ℓ = 1 → y = 1) :
    ∃ a : K →ₜ* L, (∀ x, j (a x) = i x) ∧
      ∀ m : ℕ, Function.Bijective (abelianModPowerMap (ℓ ^ m) a) := by
  obtain ⟨a, hs, ha⟩ := exists_surjective_comparison_of_range_eq i j hj hr
  have hb : Function.Bijective (abelianModPowerMap ℓ a) := by
    refine bijective_abelianModPowerMap_of_finite_quotients.{u, 0, v} ℓ a hs ?_
    intro x hx A _ _ _ _ hA χ
    have h : i x = 1 := by rw [← ha, hx, map_one]
    exact map_eq_one_of_abelianModPowerMk_eq_one _ _ (hi x h) χ (fun _ ↦ hA _)
  exact ⟨a, ha, bijective_abelianModPowerMap_pow_of_torsion_free ℓ a hs hb.1 ht⟩

/-- A conjugation-compatible comparison of the two geometric subgroups
induces an equivariant comparison on the corresponding power quotients. -/
theorem exists_power_equiv_of_comparison {A : Type*} [CommGroup A]
    (n : ℕ) (a : K →ₜ* L) (ha : Function.Bijective (abelianModPowerMap n a))
    (e : abelianModPower K n ≃* A) (F : MulAut (TopologicalAbelianization L))
    (R : MulAut A) (h : ∀ x : K, ∃ y : K,
      F (TopologicalAbelianization.mk L (a x)) = TopologicalAbelianization.mk L (a y) ∧
      e (abelianModPowerMk K n y) = R (e (abelianModPowerMk K n x))) :
    ∃ t : abelianModPower L n ≃* A, ∀ z, t (powerQuotientAction n F z) = R (t z) := by
  let d := MulEquiv.ofBijective (abelianModPowerMap n a) ha
  refine ⟨d.symm.trans e, fun z ↦ ?_⟩
  obtain ⟨x, rfl⟩ := d.surjective z
  obtain ⟨x, rfl⟩ := abelianModPowerMk_surjective (G := K) n x
  obtain ⟨y, hy, he⟩ := h x
  have hxy : powerQuotientAction n F (d (abelianModPowerMk K n x)) =
      d (abelianModPowerMk K n y) :=
    congrArg (QuotientGroup.mk' (powMonoidHom (α := TopologicalAbelianization L) n).range) hy
  rw [hxy]
  change e (d.symm (d _)) = R (e (d.symm (d _)))
  rw [d.symm_apply_apply, d.symm_apply_apply, he]

end ProCGroups.Abelian
