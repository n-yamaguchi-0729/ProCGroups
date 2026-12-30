/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.FullTateFiniteKernel
public import Nyll.ProCGroups.Abelian.FullTateCharacters
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# The integral connecting isomorphism for a full Tate module

Given an endomorphism f with finite kernel, lift a point z in its kernel
to a Tate family u with uₘ = z. Write f(u) = m v. The class of v modulo
f(T) is independent of both the denominator and the family. This is the
connecting map for f = Fⁿ − 1 on geometric points over a finite field.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.FullTateModule

variable {M : Type*} [AddCommGroup M] (f : M →+ M)

local notation "T" => FullTateModule M

/-- Comparing two denominators by their product proves independence of
all choices in the integral formula. -/
theorem quotient_eq_of_divisions (a b : ℕ+) (u v x y : T)
    (he : evaluation M a u = evaluation M b v)
    (hx : map f u = (a : ℕ) • x) (hy : map f v = (b : ℕ) • y) :
    QuotientAddGroup.mk' (map f).range x = QuotientAddGroup.mk' (map f).range y := by
  let z := (b : ℕ) • u - (a : ℕ) • v
  have hz : evaluation M (a * b) z = 0 := by
    unfold z
    rw [map_sub, map_nsmul, map_nsmul, evaluation_compatible, mul_comm a b,
      evaluation_compatible, he, sub_self]
  obtain ⟨t, ht⟩ := exists_nsmul_eq_of_evaluation_eq_zero (a * b) z hz
  have h : ((a * b : ℕ+) : ℕ) • map f t = ((a * b : ℕ+) : ℕ) • (x - y) := by
    rw [← map_nsmul, ht]
    unfold z
    rw [map_sub, map_nsmul, map_nsmul, hx, hy, nsmul_sub, PNat.mul_coe, mul_nsmul',
      mul_nsmul', smul_comm (b : ℕ) (a : ℕ) x]
  have ht' : map f t = x - y := by
    apply sub_eq_zero.mp
    apply eq_zero_of_nsmul_eq_zero _ (a * b).pos
    rw [nsmul_sub, h, sub_self]
  apply sub_eq_zero.mp
  rw [← map_sub]
  exact (QuotientAddGroup.eq_zero_iff (N := (map f).range) _).mpr ⟨t, ht'⟩

variable [Finite f.ker] [∀ n : ℕ+, Finite (torsionLevel M n)]
variable (hdiv : ∀ m : ℕ, m ≠ 0 → Function.Surjective (fun x : M => m • x))

include hdiv in
/-- The kernel of f on the original group is naturally isomorphic to the
cokernel of f on its full integral Tate module. The displayed formula works
for every possible denominator. -/
theorem exists_connectingEquiv :
    ∃ δ : f.ker ≃+ T ⧸ (map f).range, ∀ (z : f.ker) (m : ℕ+) (u v : T),
      evaluation M m u = z.val → map f u = (m : ℕ) • v →
        δ z = QuotientAddGroup.mk' (map f).range v := by
  let d := kernelOrder f
  let q := QuotientAddGroup.mk' (map f).range
  have lift (z : f.ker) : ∃ u : T, evaluation M d u = z.val := by
    have hz : (d : ℕ) • z.val = 0 := congrArg Subtype.val (card_nsmul_eq_zero' (x := z))
    obtain ⟨u, hu⟩ := projection_surjective_of_divisible hdiv d ⟨z.val, hz⟩
    exact ⟨u, congrArg Subtype.val hu⟩
  choose u hu using lift
  have divide (z : f.ker) : ∃ v : T, map f (u z) = (d : ℕ) • v := by
    have h : evaluation M d (map f (u z)) = 0 := by
      rw [evaluation_map, hu]
      exact z.property
    obtain ⟨v, hv⟩ := exists_nsmul_eq_of_evaluation_eq_zero d _ h
    exact ⟨v, hv.symm⟩
  choose v hv using divide
  have he (z : f.ker) (m : ℕ+) (a b : T) (ha : evaluation M m a = z.val)
      (hb : map f a = (m : ℕ) • b) : q (v z) = q b :=
    quotient_eq_of_divisions f d m (u z) a (v z) b ((hu z).trans ha.symm) (hv z) hb
  let δ : f.ker →+ T ⧸ (map f).range :=
    { toFun := fun z => q (v z)
      map_zero' := (he 0 d 0 0 (map_zero _) (by rw [map_zero, nsmul_zero])).trans (map_zero q)
      map_add' := fun x y => (he (x + y) d (u x + u y) (v x + v y)
        (by rw [map_add, hu, hu]; rfl)
        (by rw [map_add, hv, hv, nsmul_add])).trans (map_add q _ _) }
  have hi : Function.Injective δ := by
    intro x y hxy
    have h : q (v x - v y) = 0 := (map_sub q _ _).trans (sub_eq_zero.mpr hxy)
    obtain ⟨t, ht⟩ := (QuotientAddGroup.eq_zero_iff (N := (map f).range) _).mp h
    have ht' : u x - u y = (d : ℕ) • t := by
      apply map_injective_of_finite_ker f
      rw [map_sub, hv, hv, map_nsmul, ht, nsmul_sub]
    apply Subtype.ext
    apply sub_eq_zero.mp
    rw [← hu, ← hu, ← map_sub, ht', map_nsmul]
    exact evaluation_annihilated t d
  have hs : Function.Surjective δ := by
    intro c
    obtain ⟨b, rfl⟩ := QuotientAddGroup.mk'_surjective (map f).range c
    obtain ⟨a, ha⟩ := card_ker_nsmul_mem_range f hdiv b
    have hb : evaluation M d a ∈ f.ker := by
      rw [AddMonoidHom.mem_ker, ← evaluation_map, ha, map_nsmul]
      exact evaluation_annihilated b d
    exact ⟨⟨_, hb⟩, he ⟨_, hb⟩ d a b rfl ha⟩
  exact ⟨AddEquiv.ofBijective δ ⟨hi, hs⟩, he⟩

/-- The integral connecting isomorphism, normalized by f(u) = m v. -/
def connectingEquiv : f.ker ≃+ T ⧸ (map f).range :=
  (exists_connectingEquiv f hdiv).choose

/-- Evaluation by any compatible family lifting the given torsion point. -/
theorem connectingEquiv_apply (z : f.ker) (m : ℕ+) (u v : T)
    (hu : evaluation M m u = z.val) (hv : map f u = (m : ℕ) • v) :
    connectingEquiv f hdiv z = QuotientAddGroup.mk' (map f).range v :=
  (exists_connectingEquiv f hdiv).choose_spec z m u v hu hv

end ProCGroups.FullTateModule
