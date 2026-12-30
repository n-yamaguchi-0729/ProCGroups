/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Profinite.FixedPointFreeQuotients
public import Nyll.ProCGroups.GroupTheory.SmallOrderAutomorphisms

/-!
# Surjectivity of the commutator map on a profinite Frobenius kernel

In every finite kernel image the automorphism is fixed-point-free,
so its commutator map is bijective. The original image is compact and
therefore closed, and membership can be checked in these images.
-/

@[expose] public section

namespace ProCGroups

open _root_.Subgroup ProC.OpenNormalSubgroup _root_.MonoidHom

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  {K H : Subgroup G} [K.Normal] {σ : Set ℕ}

private theorem fixedPointFree_conjugation_image
    (hk : IsProfiniteHall σ K) (hh : IsClosed (H : Set G)) (hc : K.IsComplement' H)
    (hf : IsFixedPointFreeOn H K) {a : G} (ha : a ∈ H) (hn : a ≠ 1)
    (U : OpenNormalSubgroup G) :
    let L := K.map (quotientProj U).toMonoidHom
    let _ : L.Normal := Subgroup.Normal.map inferInstance _ (quotientProj_surjective U)
    FixedPointFree (MulAut.conjNormal (H := L) (quotientProj U a)) := by
  intro L hL x he
  have hcomm : Commute (quotientProj U a) x.val :=
    mul_inv_eq_iff_eq_mul.mp (congrArg Subtype.val he)
  obtain ⟨b, hb, he'⟩ := x.property
  apply Subtype.ext
  change x.val = 1
  change quotientProj U b = x.val at he'
  rw [← he'] at hcomm ⊢
  exact (isFixedPointFreeOn_iff_quotient hk hh hc).mp hf U a ha hn b hb hcomm

/-- Every element of the normal factor is a commutator with any
prescribed nonidentity element of the fixed-point-free complement. -/
theorem IsFixedPointFreeOn.surjective_commutatorMap
    (hf : IsFixedPointFreeOn H K) (hk : IsProfiniteHall σ K) (hh : IsClosed (H : Set G))
    (hc : K.IsComplement' H) {a : G} (ha : a ∈ H) (hn : a ≠ 1) :
    Function.Surjective (commutatorMap (MulAut.conjNormal (H := K) a)) := by
  intro x
  let f (b : G) := b / (a * b * a⁻¹)
  have hcf : Continuous f := continuous_id.div'
    ((continuous_const.mul continuous_id).mul continuous_const)
  have hcl := (hk.isClosed.isCompact.image hcf).isClosed
  have hx : x.val ∈ f '' (K : Set G) := by
    apply (mem_closed_iff_forall_openNormal_quotient hcl).mpr
    intro U
    let q := (quotientProj U).toMonoidHom
    let L := K.map q
    have : L.Normal := Subgroup.Normal.map inferInstance q (quotientProj_surjective U)
    have hfree : FixedPointFree (MulAut.conjNormal (H := L) (q a)) :=
      fixedPointFree_conjugation_image hk hh hc hf ha hn U
    obtain ⟨z, hz⟩ := hfree.commutatorMap_surjective ⟨q x.val, mem_map_of_mem _ x.property⟩
    obtain ⟨b, hb, he⟩ := z.property
    refine ⟨f b, ⟨b, hb, rfl⟩, ?_⟩
    change q (b / (a * b * a⁻¹)) = q x.val
    rw [map_div, map_mul, map_mul, map_inv, he]
    exact congrArg Subtype.val hz
  obtain ⟨b, hb, he⟩ := hx
  exact ⟨⟨b, hb⟩, Subtype.ext he⟩

end ProCGroups
