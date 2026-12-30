/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.GroupTheory.IsolatedSubgroup
public import Mathlib.GroupTheory.Complement

/-!
# Fixed-point-free conjugation in a semidirect product

These equivalences are purely algebraic and hold for infinite groups.
-/

@[expose] public section

namespace ProCGroups

open _root_.Subgroup

variable {G : Type*} [Group G] {H K : Subgroup G}

/-- Conjugation by any nonidentity element of `H` is fixed-point-free
on `K` outside the identity. -/
def IsFixedPointFreeOn (H K : Subgroup G) : Prop :=
  ∀ a ∈ H, a ≠ 1 → ∀ k ∈ K, Commute a k → k = 1

/-- An isolated subgroup acts freely away from the identity
on any disjoint subgroup. -/
theorem IsIsolatedSubgroup.fixedPointFree (h : IsIsolatedSubgroup H)
    (hd : Disjoint K H) : IsFixedPointFreeOn H K :=
  fun _ ha hn _ hk hc ↦ disjoint_def.mp hd hk (h.mem_of_commute ha hn hc.symm)

/-- When the kernel set is a subgroup, the centralizer of every
nonidentity element of it lies in that subgroup. -/
theorem IsIsolatedSubgroup.centralizer_le (h : IsIsolatedSubgroup H)
    (he : (K : Set G) = frobeniusKernelSet H) {k : G} (hk : k ∈ K) (hnk : k ≠ 1) :
    centralizer ({k} : Set G) ≤ K := by
  intro x hx
  have hcx : Commute k x := mem_centralizer_iff.mp hx _ (Set.mem_singleton k)
  rw [← SetLike.mem_coe, he]
  intro a ha
  by_contra hne
  have hn' : MulAut.conj a x ≠ 1 :=
    fun hh ↦ hne ((MulAut.conj a).injective (hh.trans (map_one _).symm))
  have ht : MulAut.conj a k ∈ H := h.mem_of_commute ha hn' (hcx.map (MulAut.conj a))
  exact hnk ((show k ∈ frobeniusKernelSet H from he ▸ (show k ∈ (K : Set G) from hk)) a ht)

variable [hn : K.Normal]

/-- **Ribes–Zalesskii, Lemma 4.6.3.** A nontrivial proper complement is
isolated exactly when it acts fixed-point-freely on the normal factor. -/
theorem isIsolatedSubgroup_iff_fixedPointFree (hb : H ≠ ⊥) (ht : H ≠ ⊤)
    (hc : K.IsComplement' H) : IsIsolatedSubgroup H ↔ IsFixedPointFreeOn H K := by
  refine ⟨fun h ↦ h.fixedPointFree hc.disjoint, fun h ↦ ⟨hb, ht, ?_⟩⟩
  intro x g hx hx' hg
  obtain ⟨k, hk, b, hb', rfl⟩ := mem_sup_of_normal_left.mp
    (show g ∈ K ⊔ H from hc.sup_eq_top.symm ▸ mem_top g)
  let a := b * x * b⁻¹
  have ha : a ∈ H := H.mul_mem (H.mul_mem hb' hx) (H.inv_mem hb')
  have ha' : a ≠ 1 := fun he ↦ hx' ((MulAut.conj b).injective (he.trans (map_one _).symm))
  have he : k * a * k⁻¹ ∈ H := by
    rw [mul_inv_rev] at hg
    simpa only [a, mul_assoc] using hg
  have hm : k * a * k⁻¹ * a⁻¹ ∈ K := by
    rw [mul_assoc k a, mul_assoc k]
    exact K.mul_mem hk (hn.conj_mem _ (K.inv_mem hk) _)
  have hck : Commute a k := (mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp
    (disjoint_def.mp hc.disjoint hm (H.mul_mem he (H.inv_mem ha))))).symm
  rwa [h a ha ha' k hk hck, one_mul]

/-- Every disjoint normal subgroup lies in the Frobenius kernel set. -/
theorem subset_frobeniusKernelSet (hd : Disjoint K H) : (K : Set G) ⊆ frobeniusKernelSet H := by
  intro x hx a ha
  have he := disjoint_def.mp hd (hn.conj_mem _ hx a) ha
  exact (MulAut.conj a).injective (he.trans (map_one _).symm)

end ProCGroups
