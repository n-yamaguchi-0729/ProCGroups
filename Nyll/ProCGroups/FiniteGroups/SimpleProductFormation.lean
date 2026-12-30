/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGroups.SimpleProducts
public import Mathlib.GroupTheory.QuotientGroup.Finite
public import Mathlib.Data.Fintype.Pi

/-!
# Formation of products of simple groups

For quotient closure we use induction. When the kernel is nontrivial, a simple
test map detects one of its elements. The kernel of the test map still surjects
onto the given quotient, giving a reduction in order.
-/

@[expose] public section

namespace ProCGroups.FiniteGroupClass

universe u

variable (Δ : FiniteGroupClass.{u})

/-- Epimorphic images of groups separated by simple quotients in Δ
are again separated by these quotients. -/
theorem simpleProducts_of_surjective {G H : Type u} [Group G] [Group H]
    (hG : simpleProducts Δ G) {q : G →* H} (hq : Function.Surjective q) :
    simpleProducts Δ H := by
  generalize hm : Nat.card G = m
  induction m using Nat.strong_induction_on generalizing G with
  | ind m ih =>
    by_cases hi : Function.Injective q
    · exact (simpleProducts Δ).mem_of_mulEquiv (MulEquiv.ofBijective q ⟨hi, hq⟩) hG
    rw [injective_iff_map_eq_one] at hi
    push Not at hi
    obtain ⟨x, hx, hx'⟩ := hi
    obtain ⟨S, g, hs, _, f, hf, hne⟩ := hG.2 x hx'
    have hsurj : Function.Surjective (q.comp f.ker.subtype) := by
      intro y
      obtain ⟨a, rfl⟩ := hq y
      obtain ⟨b, hb⟩ := surjective_restrict_of_simple q.ker hf hx hne (f a)
      change f b = f a at hb
      refine ⟨⟨a * (b : G)⁻¹, ?_⟩, ?_⟩
      · rw [MonoidHom.mem_ker, map_mul, map_inv, hb, mul_inv_cancel]
      · change q (a * (b : G)⁻¹) = q a
        rw [map_mul, map_inv, (show q b = 1 from b.property), inv_one, mul_one]
    have := hG.1
    have hlt : f.ker < ⊤ := lt_top_iff_ne_top.mpr fun he ↦ hne
      (show x ∈ f.ker from he.symm ▸ Subgroup.mem_top x)
    have hcard := Subgroup.card_lt_of_lt hlt
    rw [Subgroup.card_top, hm] at hcard
    exact ih _ hcard (simpleProducts_normalSubgroupClosed Δ _ hG) hsurj rfl

/-- Products of allowed simple groups are closed under finite subdirect products. -/
theorem simpleProducts_finiteSubdirectProductClosed :
    FiniteSubdirectProductClosed (simpleProducts Δ) := by
  intro ι _ G _ H _ f hi hs hH
  have : ∀ i, Finite (H i) := fun i ↦ (hH i).1
  refine ⟨Finite.of_injective f hi, ?_⟩
  intro x hx
  obtain ⟨i, hix⟩ : ∃ i, f x i ≠ 1 := by
    by_contra! hc
    exact hx (hi ((funext hc).trans (map_one f).symm))
  obtain ⟨S, g, hsimple, hS, p, hp, hne⟩ := (hH i).2 _ hix
  exact ⟨S, g, hsimple, hS, p.comp ((Pi.evalMonoidHom H i).comp f), hp.comp (hs i), hne⟩

/-- The direct products of simple groups from Δ form a formation, even
if some of the simple groups are abelian (Ribes–Zalesskii, §2.1). -/
theorem simpleProducts_formation : Formation (simpleProducts Δ) :=
  ⟨fun N _ hG ↦ simpleProducts_of_surjective Δ hG (QuotientGroup.mk'_surjective N),
    simpleProducts_finiteSubdirectProductClosed Δ⟩

end ProCGroups.FiniteGroupClass
