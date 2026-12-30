/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.NormalSubgroups.SimpleProducts.ClosedSupport

/-!
# Splitting the abelian and nonabelian components

Multiplication gives a topological isomorphism from the product of
the two intersections onto the original closed normal subgroup.
-/

@[expose] public section

namespace ProCGroups.NormalSubgroups.SimpleProduct

variable {ι : Type*} {S : ι → Type*} [∀ i, Group (S i)] [∀ i, TopologicalSpace (S i)]
  (K : Subgroup (∀ i, S i)) (t : Set ι)

/-- Multiply subgroup elements supported on complementary sets of coordinates. -/
def combine [∀ i, ContinuousMul (S i)] :
    (↥(K ⊓ supported S tᶜ) × ↥(K ⊓ supported S t)) →ₜ* K where
  toFun z := ⟨z.1.val * z.2.val, K.mul_mem z.1.property.1 z.2.property.1⟩
  map_one' := Subtype.ext (one_mul _)
  map_mul' x y := by
    apply Subtype.ext
    change x.1.val * y.1.val * (x.2.val * y.2.val) =
      x.1.val * x.2.val * (y.1.val * y.2.val)
    funext i
    by_cases hi : i ∈ t
    · have h : y.1.val i = 1 := mem_supported.mp y.1.property.2 i (fun h ↦ h hi)
      simp only [Pi.mul_apply, h, one_mul, mul_one, mul_assoc]
    · have h := mem_supported.mp x.2.property.2 i hi
      simp only [Pi.mul_apply, h, one_mul, mul_one, mul_assoc]
  continuous_toFun := ((continuous_subtypeVal.comp continuous_fst).mul
    (continuous_subtypeVal.comp continuous_snd)).subtype_mk _

variable {K t}

/-- Multiplication of elements on disjoint supports is injective. -/
theorem combine_injective [∀ i, ContinuousMul (S i)] : Function.Injective (combine K t) := by
  apply (injective_iff_map_eq_one _).mpr
  rintro ⟨x, y⟩ h
  have he : x.val * y.val = 1 := congrArg Subtype.val h
  have hx : x.val = 1 := by
    funext i
    by_cases hi : i ∈ t
    · exact mem_supported.mp x.property.2 i (fun h ↦ h hi)
    · have hi' := congrFun he i
      rwa [Pi.mul_apply, mem_supported.mp y.property.2 i hi, mul_one] at hi'
  rw [hx, one_mul] at he
  exact Prod.ext (Subtype.ext hx) (Subtype.ext he)

variable [∀ i, T2Space (S i)] [∀ i, CompactSpace (S i)] [∀ i, ContinuousMul (S i)]
  [∀ i, IsSimpleGroup (S i)] [K.Normal]

/-- If all coordinates in t are nonabelian, both components of every
element of the closed normal subgroup are again in that subgroup. -/
theorem combine_surjective (hc : IsClosed (K : Set (∀ i, S i)))
    (hn : ∀ i ∈ t, IsNoncommutativeGroup (S i)) : Function.Surjective (combine K t) := by
  classical
  intro x
  let z : ∀ i, S i := fun i ↦ if i ∈ t then x.val i else 1
  have hz : z ∈ supported S (t ∩ active K) := by
    apply mem_supported.mpr
    intro i hi
    by_cases ht : i ∈ t
    · exact (ite_eq_left ht).trans (eq_one_of_not_active
        (fun h ↦ hi ⟨ht, h⟩) x.property)
    · exact ite_eq_right ht
  have hk : z ∈ K := supported_le_of_noncommutative hc Set.inter_subset_right
    (fun i hi ↦ hn i hi.1) hz
  have ht : z ∈ supported S t := mem_supported.mpr fun _ hi ↦ ite_eq_right hi
  have hu : x.val * z⁻¹ ∈ supported S tᶜ := by
    apply mem_supported.mpr
    intro i hi
    have h : z i = x.val i := ite_eq_left (not_not.mp hi)
    rw [Pi.mul_apply, Pi.inv_apply, h, mul_inv_cancel]
  exact ⟨(⟨_, K.mul_mem x.property (K.inv_mem hk), hu⟩, ⟨z, hk, ht⟩),
    Subtype.ext (inv_mul_cancel_right x.val z)⟩

/-- **Ribes–Zalesskii, Lemma 8.2.4(c).** A closed normal subgroup is the
direct product of its intersections with the abelian and nonabelian parts.
More generally any set of nonabelian coordinates can be split off. -/
noncomputable def combineEquiv (hc : IsClosed (K : Set (∀ i, S i)))
    (hn : ∀ i ∈ t, IsNoncommutativeGroup (S i)) :
    (↥(K ⊓ supported S tᶜ) × ↥(K ⊓ supported S t)) ≃ₜ* K := by
  have h (s : Set ι) : CompactSpace ↥(K ⊓ supported S s) :=
    isCompact_iff_compactSpace.mp (hc.inter (isClosed_supported S s)).isCompact
  have := h t
  have := h tᶜ
  exact ContinuousMulEquiv.ofBijectiveCompactToT2 _ (combine K t).continuous_toFun
    ⟨combine_injective, combine_surjective hc hn⟩

end ProCGroups.NormalSubgroups.SimpleProduct
