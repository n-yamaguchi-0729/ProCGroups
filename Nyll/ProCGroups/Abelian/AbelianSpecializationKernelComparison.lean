/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.AbelianKernelPrimary

/-! # Comparing the actual abelian specialization kernels at one mixed-characteristic place -/

@[expose] public section

noncomputable section

open ProCGroups ProCGroups.ProC

namespace ProCGroups.Abelian

/-- On a common abelian source, injectivity at all primes distinct from the
residue characteristic reduces equality of the two full specialization
kernels to equality of their characteristic-primary kernels. -/
theorem ker_eq_of_primaryQuotientMap_ker_eq
    {A B C : Type*} [CommGroup A] [CommGroup B] [CommGroup C]
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
    [IsTopologicalGroup A] [IsTopologicalGroup B] [IsTopologicalGroup C]
    [CompactSpace B] [CompactSpace C] [T2Space B] [T2Space C]
    [TotallyDisconnectedSpace B] [TotallyDisconnectedSpace C]
    (p : ℕ) [Fact p.Prime] (s : A →ₜ* B) (t : A →ₜ* C)
    (hS : ∀ q [Fact q.Prime], q ≠ p → Function.Injective (primaryQuotientMap q s))
    (hT : ∀ q [Fact q.Prime], q ≠ p → Function.Injective (primaryQuotientMap q t))
    (h : (primaryQuotientMap p s).toMonoidHom.ker =
      (primaryQuotientMap p t).toMonoidHom.ker) :
    s.toMonoidHom.ker = t.toMonoidHom.ker := by
  ext x
  change s x = 1 ↔ t x = 1
  have hq (q : ℕ) [Fact q.Prime] :
      primaryQuotientMap q s (QuotientGroup.mk' _ x) = 1 ↔
        primaryQuotientMap q t (QuotientGroup.mk' _ x) = 1 := by
    by_cases hqp : q = p
    · subst q
      change QuotientGroup.mk' _ x ∈ (primaryQuotientMap p s).toMonoidHom.ker ↔
        QuotientGroup.mk' _ x ∈ (primaryQuotientMap p t).toMonoidHom.ker
      rw [h]
    · constructor
      · intro hs
        have hx : QuotientGroup.mk' _ x = 1 := (hS q hqp) (hs.trans (map_one _).symm)
        rw [hx, map_one]
      · intro ht
        have hx : QuotientGroup.mk' _ x = 1 := (hT q hqp) (ht.trans (map_one _).symm)
        rw [hx, map_one]
  constructor
  · intro hx
    apply eq_one_of_forall_primaryQuotient (t x)
    intro q _
    rw [← primaryQuotientMap_apply_mk]
    exact (hq q).mp (by rw [primaryQuotientMap_apply_mk, hx, map_one])
  · intro hx
    apply eq_one_of_forall_primaryQuotient (s x)
    intro q _
    rw [← primaryQuotientMap_apply_mk]
    exact (hq q).mpr (by rw [primaryQuotientMap_apply_mk, hx, map_one])

end ProCGroups.Abelian
