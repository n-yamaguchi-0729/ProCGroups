/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ProCGroups.Abelian.AbelianModPower
public import Nyll.ProCGroups.Abelian.PrimeToPowerQuotient
public import Nyll.ProCGroups.ProC.Quotients.LeftQuotientProjectionSections
public import Nyll.ProCGroups.FiniteStepSolvableQuotients.ProsolvableCriterion
public import Mathlib.Algebra.Group.Shrink

/-! # Detecting isomorphisms of abelianizations modulo powers

Finite abelian quotients detect the kernel of the canonical map to the
abelianization modulo `n`. For a surjection, injectivity modulo `n` then
propagates to all powers of `n` when the target abelianization has no
`n`-torsion.
-/

public section

universe u v w

open ProCGroups.ProC ProCGroups.FiniteStepSolvableQuotients

namespace ProCGroups.Abelian

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {H : Type w} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

/-- The universal abelian quotient modulo `n` is annihilated by `n`. -/
theorem abelianModPower_pow_eq_one (n : ℕ) (z : abelianModPower G n) : z ^ n = 1 := by
  let P := (powMonoidHom (α := TopologicalAbelianization G) n).range
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective P z
  rw [← map_pow]
  exact (QuotientGroup.eq_one_iff (N := P) _).mpr ⟨a, rfl⟩

/-- It suffices to test one element in finite targets of any fixed universe. -/
theorem abelianModPowerMk_eq_one_of_finite_quotients
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] (n : ℕ) (g : G)
    (h : ∀ (A : Type v) [CommGroup A] [Finite A] [TopologicalSpace A] [DiscreteTopology A],
      (∀ a : A, a ^ n = 1) → ∀ χ : G →ₜ* A, χ g = 1) :
    abelianModPowerMk G n g = 1 := by
  classical
  let B := TopologicalAbelianization G
  let P := (powMonoidHom (α := B) n).range
  have : TotallyDisconnectedSpace B :=
    totallyDisconnectedSpace_quotient_closedNormal
      (Subgroup.closedCommutator G) (Subgroup.isClosed_closedCommutator G)
  have hp : IsClosed (P : Set B) := isClosed_powMonoidHom_range_of_compact B n
  have : TotallyDisconnectedSpace (abelianModPower G n) :=
    totallyDisconnectedSpace_quotient_closedNormal P hp
  by_contra hg
  obtain ⟨U, hU⟩ := exists_openNormalSubgroup_not_mem hg
  let Q := abelianModPower G n ⧸ (U : Subgroup (abelianModPower G n))
  let π : abelianModPower G n →ₜ* Q := ProC.OpenNormalSubgroup.quotientProj U
  let : Fintype Q := Fintype.ofFinite _
  let : Small.{v} Q := Small.mk' ((Fintype.equivFin Q).trans Equiv.ulift.symm)
  let : Finite (Shrink.{v} Q) := Finite.of_equiv Q (equivShrink Q)
  let : TopologicalSpace (Shrink.{v} Q) := ⊥
  let : DiscreteTopology (Shrink.{v} Q) := ⟨rfl⟩
  let e : Shrink.{v} Q ≃* Q := Shrink.mulEquiv
  let ψ : Q →ₜ* Shrink.{v} Q := ⟨e.symm.toMonoidHom, continuous_of_discreteTopology⟩
  have hpow (a : Shrink.{v} Q) : a ^ n = 1 := by
    obtain ⟨z, hz⟩ := ProC.OpenNormalSubgroup.quotientProj_surjective U (e a)
    apply e.injective
    rw [map_pow, map_one, ← hz, ← map_pow, abelianModPower_pow_eq_one, map_one]
  apply hU
  apply ProC.OpenNormalSubgroup.quotientProj_eq_one_iff.mp
  apply e.symm.injective
  rw [map_one]
  exact h (Shrink.{v} Q) hpow (ψ.comp (π.comp (abelianModPowerMk G n)))

/-- A bounded-exponent character may have values in a larger group. Only
the exponent of its image is relevant for descent to the quotient. -/
theorem map_eq_one_of_abelianModPowerMk_eq_one
    {A : Type v} [CommGroup A] [TopologicalSpace A] [T1Space A]
    (n : ℕ) (g : G) (hg : abelianModPowerMk G n g = 1)
    (χ : G →ₜ* A) (hχ : ∀ a, χ a ^ n = 1) : χ g = 1 := by
  let r : G →ₜ* χ.toMonoidHom.range :=
    ⟨χ.toMonoidHom.rangeRestrict, χ.continuous.subtype_mk _⟩
  have hr (a : χ.toMonoidHom.range) : a ^ n = 1 := by
    obtain ⟨z, rfl⟩ := χ.toMonoidHom.rangeRestrict_surjective a
    exact Subtype.ext (hχ z)
  have he : abelianModPowerLift n r hr (abelianModPowerMk G n g) = 1 := by
    rw [hg, map_one]
  exact congrArg Subtype.val he

/-- One open common kernel suffices for finiteness of the actual quotient
by commutators and powers. -/
theorem finite_abelianModPower_of_common_open_kernel
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] (n : ℕ)
    (U : OpenNormalSubgroup G)
    (hU : ∀ (A : Type v) [CommGroup A] [Finite A] [TopologicalSpace A] [DiscreteTopology A],
      (∀ a : A, a ^ n = 1) → ∀ χ : G →ₜ* A, U.toSubgroup ≤ χ.toMonoidHom.ker) :
    Finite (abelianModPower G n) := by
  have hk : (U : Subgroup G) ≤ (abelianModPowerMk G n).toMonoidHom.ker := by
    intro g hg
    refine abelianModPowerMk_eq_one_of_finite_quotients.{u, v} n g ?_
    intro A _ _ _ _ hA χ
    exact hU A hA χ hg
  let r := QuotientGroup.lift (U : Subgroup G) (abelianModPowerMk G n).toMonoidHom hk
  apply Finite.of_surjective r
  intro z
  obtain ⟨g, rfl⟩ := abelianModPowerMk_surjective (G := G) n z
  exact ⟨QuotientGroup.mk' (U : Subgroup G) g, rfl⟩

/-- Surjectivity passes to the abelianizations modulo any power. -/
theorem abelianModPowerMap_surjective (n : ℕ) (f : G →ₜ* H) (hf : Function.Surjective f) :
    Function.Surjective (abelianModPowerMap n f) := by
  intro z
  obtain ⟨y, rfl⟩ := abelianModPowerMk_surjective (G := H) n z
  obtain ⟨x, rfl⟩ := hf y
  exact ⟨abelianModPowerMk G n x, rfl⟩

/-- A profinite surjection whose kernel is killed by all finite abelian
quotients of exponent dividing `n` is an isomorphism on abelianizations
modulo `n`. -/
theorem bijective_abelianModPowerMap_of_finite_quotients
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] [T2Space H]
    (n : ℕ) (f : G →ₜ* H) (hf : Function.Surjective f)
    (h : ∀ g : G, f g = 1 →
      ∀ (A : Type v) [CommGroup A] [Finite A] [TopologicalSpace A] [DiscreteTopology A],
        (∀ a : A, a ^ n = 1) → ∀ χ : G →ₜ* A, χ g = 1) :
    Function.Bijective (abelianModPowerMap n f) := by
  have hk : f.ker ≤ (abelianModPowerMk G n).ker :=
    fun g hg ↦ abelianModPowerMk_eq_one_of_finite_quotients n g (h g hg)
  let P := (powMonoidHom (α := TopologicalAbelianization G) n).range
  have : IsClosed (P : Set (TopologicalAbelianization G)) :=
    isClosed_powMonoidHom_range_of_compact _ n
  have : T2Space (abelianModPower G n) := QuotientGroup.instT2Space (H := P)
  let ψ := factorThroughOfSurjective f hf (abelianModPowerMk G n) hk
  let r := abelianModPowerLift n ψ (abelianModPower_pow_eq_one n)
  have hr : Function.LeftInverse r (abelianModPowerMap n f) := by
    intro z
    obtain ⟨g, rfl⟩ := abelianModPowerMk_surjective (G := G) n z
    change ψ (f g) = abelianModPowerMk G n g
    exact DFunLike.congr_fun
      (factorThroughOfSurjective_comp f hf (abelianModPowerMk G n) hk) g
  exact ⟨hr.injective, abelianModPowerMap_surjective n f hf⟩

/-- A surjection inducing an injection modulo `n` induces an isomorphism
modulo every power of `n` if the target abelianization has no `n`-torsion. -/
theorem bijective_abelianModPowerMap_pow_of_torsion_free
    (n : ℕ) (f : G →ₜ* H) (hf : Function.Surjective f)
    (hinj : Function.Injective (abelianModPowerMap n f))
    (ht : ∀ y : TopologicalAbelianization H, y ^ n = 1 → y = 1) (k : ℕ) :
    Function.Bijective (abelianModPowerMap (n ^ k) f) := by
  let F := TopologicalAbelianization.map f
  have hdiv (x : TopologicalAbelianization G) (hx : F x = 1) :
      ∃ y, y ^ n = x := by
    let P := (powMonoidHom (α := TopologicalAbelianization G) n).range
    let Q := (powMonoidHom (α := TopologicalAbelianization H) n).range
    change x ∈ P
    apply (QuotientGroup.eq_one_iff (N := P) x).mp
    apply hinj
    rw [map_one]
    change QuotientGroup.mk' Q (F x) = 1
    rw [hx, map_one]
  have hdivPow (x : TopologicalAbelianization G) (hx : F x = 1) :
      ∃ y, y ^ (n ^ k) = x := by
    induction k generalizing x with
    | zero => exact ⟨x, by rw [pow_zero, pow_one]⟩
    | succ k ih =>
      obtain ⟨y, rfl⟩ := hdiv x hx
      obtain ⟨z, rfl⟩ := ih y (ht _ ((map_pow F y n).symm.trans hx))
      exact ⟨z, by rw [pow_succ, pow_mul]⟩
  refine ⟨(injective_iff_map_eq_one _).mpr ?_, abelianModPowerMap_surjective _ f hf⟩
  intro z hz
  let P := (powMonoidHom (α := TopologicalAbelianization G) (n ^ k)).range
  let Q := (powMonoidHom (α := TopologicalAbelianization H) (n ^ k)).range
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective P z
  change QuotientGroup.mk' Q (F x) = 1 at hz
  obtain ⟨y, hy⟩ := (QuotientGroup.eq_one_iff (N := Q) _).mp hz
  change y ^ (n ^ k) = F x at hy
  obtain ⟨w, rfl⟩ := TopologicalAbelianization.surjective_map_of_surjective f hf y
  have he : F (x / w ^ (n ^ k)) = 1 := by rw [map_div, map_pow, hy, div_self']
  obtain ⟨t, ht⟩ := hdivPow _ he
  apply (QuotientGroup.eq_one_iff (N := P) _).mpr
  refine ⟨t * w, ?_⟩
  change (t * w) ^ (n ^ k) = x
  rw [mul_pow, ht, div_mul_cancel]

end ProCGroups.Abelian
