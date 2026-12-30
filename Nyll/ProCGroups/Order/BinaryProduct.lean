/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Order.PrimaryIndecomposable

/-!
# Binary products and primary orders

The order of a product is obtained by adding the prime exponents of
the two factors. At a single prime a product of two nontrivial groups
cannot be procyclic.
-/

@[expose] public section

namespace ProCGroups

open Supernatural ProC

variable {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  [IsTopologicalGroup G] [IsTopologicalGroup H] [CompactSpace G] [CompactSpace H]
  [TotallyDisconnectedSpace G] [TotallyDisconnectedSpace H] [T2Space G] [T2Space H]

/-- The second factor identifies with the kernel of projection to the first. -/
def kerFstEquiv (G H : Type*) [Group G] [Group H] [TopologicalSpace G]
    [TopologicalSpace H] : (ContinuousMonoidHom.fst G H).toMonoidHom.ker ≃ₜ* H where
  toFun z := z.val.2
  invFun h := ⟨(1, h), rfl⟩
  left_inv z := Subtype.ext (Prod.ext (show 1 = z.val.1 from z.property.symm) rfl)
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := continuous_snd.comp continuous_subtypeVal
  continuous_invFun := (continuous_const.prodMk continuous_id).subtype_mk _

/-- **Ribes–Zalesskii, Proposition 2.3.2(g), binary form.** The exponents
of the orders of the factors add in a direct product. -/
theorem supernaturalOrder_prod (G H : Type*) [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H] [IsTopologicalGroup G] [IsTopologicalGroup H]
    [CompactSpace G] [CompactSpace H] [TotallyDisconnectedSpace G] [TotallyDisconnectedSpace H]
    [T2Space G] :
    supernaturalOrder (G × H) = supernaturalOrder G + supernaturalOrder H := by
  have hs : Function.Surjective (ContinuousMonoidHom.fst G H) :=
    fun x ↦ ⟨(x, 1), rfl⟩
  rw [supernaturalOrder_eq_add_ker _ hs, supernaturalOrder_congr (kerFstEquiv G H)]

/-- Multiplying primary orders at the same prime adds their exponents. -/
theorem Supernatural.primePower_add (p : Nat.Primes) (e f : ℕ∞) :
    primePower p (e + f) = primePower p e + primePower p f := by
  funext q
  rw [Pi.add_apply]
  by_cases h : q = p
  · subst q
    rw [primePower_self, primePower_self, primePower_self]
  · rw [primePower_of_ne h, primePower_of_ne h, primePower_of_ne h, zero_add]

/-- Two nontrivial profinite groups with orders powers of the same
prime have non-procyclic product. -/
theorem not_procyclic_prod_of_primary [Nontrivial G] [Nontrivial H]
    {p : Nat.Primes} {e f : ℕ∞}
    (hG : supernaturalOrder G = primePower p e)
    (hH : supernaturalOrder H = primePower p f) : ¬ HasCyclicOpenNormalBasis (G × H) := by
  have h : supernaturalOrder (G × H) = primePower p (e + f) := by
    rw [supernaturalOrder_prod, hG, hH, primePower_add]
  intro hc
  rcases hc.subsingleton_of_prod_equiv h (ContinuousMulEquiv.refl (G × H)) with hs | hs
  · exact not_subsingleton G hs
  · exact not_subsingleton H hs

end ProCGroups
