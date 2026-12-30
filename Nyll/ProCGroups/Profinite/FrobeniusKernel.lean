/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Profinite.FrobeniusComplement
public import Nyll.ProCGroups.GroupTheory.FrobeniusAction

/-!
# Intrinsic description of a profinite Frobenius kernel

The conjugates of a compact subgroup form a closed union. We descend
the covering of the ambient group by this set and a normal complement
from the finite quotients.
-/

@[expose] public section

namespace ProCGroups.IsIsolatedSubgroup

open _root_.Subgroup ProC ProC.OpenNormalSubgroup

variable {G : Type*} [Group G] {H K : Subgroup G} [K.Normal]

/-- Any normal complement in a finite Frobenius group equals
the kernel constructed from its isolated subgroup. -/
theorem eq_kernel_of_complement [Finite G] (h : IsIsolatedSubgroup H)
    (hc : K.IsComplement' H) : K = h.kernel := by
  have hle : K ≤ h.kernel := subset_frobeniusKernelSet hc.disjoint
  apply eq_of_index_dvd_index hle
  rw [hc.symm.index_eq_card, h.kernel_isComplement.symm.index_eq_card]

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [TotallyDisconnectedSpace G] {σ : Set ℕ}

/-- Every finite quotient is covered by the image of the kernel and
the conjugates of the image of the isolated Hall subgroup. -/
theorem quotient_cover (h : IsIsolatedSubgroup H) (hh : IsProfiniteHall σ H)
    (hk : IsProfiniteHall σᶜ K) (U : OpenNormalSubgroup G) (x : G ⧸ (U : Subgroup G)) :
    x ∈ K.map (quotientProj U).toMonoidHom ∨
      ∃ a, a * x * a⁻¹ ∈ H.map (quotientProj U).toMonoidHom := by
  let q := quotientProj U
  by_cases ht : H.map q.toMonoidHom = ⊤
  · exact Or.inr ⟨1, ht.symm ▸ mem_top _⟩
  have hi := h.map_of_ne_top hh q (quotientProj_surjective U) ht
  have := (inferInstance : K.Normal).map q.toMonoidHom (quotientProj_surjective U)
  have hc := ((isProfiniteHall_iff hh.isClosed).mp hh U).isComplement
    ((isProfiniteHall_iff hk.isClosed).mp hk U)
  by_cases he : ∃ a, a * x * a⁻¹ ∈ H.map q.toMonoidHom
  · exact Or.inr he
  left
  rw [hi.eq_kernel_of_complement hc.symm]
  exact fun a ha ↦ (he ⟨a, ha⟩).elim

/-- **Ribes–Zalesskii, Corollary 4.6.6(a).** The normal Hall complement
is the identity together with the elements outside all conjugates. -/
theorem eq_frobeniusKernelSet (h : IsIsolatedSubgroup H) (hh : IsProfiniteHall σ H)
    (hk : IsProfiniteHall σᶜ K) : (K : Set G) = frobeniusKernelSet H := by
  refine Set.Subset.antisymm (subset_frobeniusKernelSet (hh.isComplement hk).symm.disjoint) ?_
  let A := (fun t : G × G ↦ t.1⁻¹ * t.2 * t.1) '' (Set.univ ×ˢ (H : Set G))
  have ha : IsClosed A := ((isCompact_univ.prod hh.isClosed.isCompact).image
    ((continuous_fst.inv.mul continuous_snd).mul continuous_fst)).isClosed
  intro x hx
  have hx' : x ∈ (K : Set G) ∪ A := by
    apply (mem_closed_iff_forall_openNormal_quotient (hk.isClosed.union ha)).mpr
    intro U
    let q := (quotientProj U).toMonoidHom
    rcases h.quotient_cover hh hk U (q x) with ⟨k, hk', he⟩ | ⟨a, b, hb, he⟩
    · exact ⟨k, Or.inl hk', he⟩
    obtain ⟨g, hg⟩ := quotientProj_surjective U a
    refine ⟨g⁻¹ * b * g, Or.inr ⟨(g, b), ⟨Set.mem_univ _, hb⟩, rfl⟩, ?_⟩
    change q (g⁻¹ * b * g) = q x
    change q b = a * q x * a⁻¹ at he
    rw [map_mul, map_mul, map_inv, show q g = a from hg, he, ← mul_assoc a⁻¹,
      inv_mul_cancel_left, inv_mul_cancel_right]
  rcases hx' with hx' | ⟨⟨a, b⟩, ⟨_, hb⟩, rfl⟩
  · exact hx'
  · have he := hx a (by
      change a * (a⁻¹ * b * a) * a⁻¹ ∈ H
      rwa [← mul_assoc a, mul_inv_cancel_left, mul_inv_cancel_right])
    exact he.symm ▸ K.one_mem

/-- **Ribes–Zalesskii, Corollary 4.6.6(b).** The centralizer of each
nonidentity kernel element is contained in the kernel. -/
theorem centralizer_le_normal_hall (h : IsIsolatedSubgroup H) (hh : IsProfiniteHall σ H)
    (hk : IsProfiniteHall σᶜ K) {k : G} (ha : k ∈ K) (hne : k ≠ 1) :
    centralizer ({k} : Set G) ≤ K :=
  h.centralizer_le (h.eq_frobeniusKernelSet hh hk) ha hne

end ProCGroups.IsIsolatedSubgroup
