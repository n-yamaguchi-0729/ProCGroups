/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGroups.FrobeniusKernelUniqueness
public import Nyll.ProCGroups.Profinite.FrobeniusSylow

/-!
# Uniqueness of the kernel of a profinite Frobenius group

Both finite images are Frobenius groups on a common cofinal family of
open normal quotients. Their kernels agree there by finite uniqueness.
-/

@[expose] public section

namespace ProCGroups.IsIsolatedSubgroup

open _root_.Subgroup ProC.OpenNormalSubgroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  {H K L R : Subgroup G} {σ τ : Set ℕ}

private theorem exists_kernel_tail [hn : K.Normal] (h : IsIsolatedSubgroup H)
    (hh : IsProfiniteHall σ H) (hk : IsProfiniteHall σᶜ K) :
    ∃ U : OpenNormalSubgroup G, ∀ V ≤ U,
      IsFiniteFrobeniusKernel (K.map (quotientProj V).toMonoidHom) := by
  obtain ⟨U, hu, _⟩ := h.exists_isolated_image hh
  refine ⟨U, fun V hv ↦ ?_⟩
  let f := transition (U := V) (V := U) hv
  have he : (H.map (quotientProj V).toMonoidHom).map f.toMonoidHom =
      H.map (quotientProj U).toMonoidHom := by rw [H.map_map]; rfl
  have hp : H.map (quotientProj V).toMonoidHom ≠ ⊤ := by
    intro ht
    apply hu.ne_top
    rw [← he, ht, map_top_of_surjective _ (transition_surjective hv)]
  have hi := h.map_of_ne_top hh _ (quotientProj_surjective V) hp
  have := hn.map (quotientProj V).toMonoidHom (quotientProj_surjective V)
  rw [hi.eq_kernel_of_complement (hk.complement_image hh.isClosed (hh.isComplement hk).symm V)]
  exact hi.isFiniteFrobeniusKernel

/-- Two isolated Hall subgroups have the same normal Hall complement,
even if initially given for different sets of primes. -/
theorem normal_hall_eq [K.Normal] [R.Normal] (h : IsIsolatedSubgroup H)
    (hh : IsProfiniteHall σ H) (hk : IsProfiniteHall σᶜ K)
    (hl : IsIsolatedSubgroup L) (hl' : IsProfiniteHall τ L)
    (hr : IsProfiniteHall τᶜ R) : K = R := by
  obtain ⟨U, hu⟩ := h.exists_kernel_tail hh hk
  obtain ⟨V, hv⟩ := hl.exists_kernel_tail hl' hr
  have he (W : OpenNormalSubgroup G) :
      K.map (quotientProj W).toMonoidHom = R.map (quotientProj W).toMonoidHom := by
    let T := W ⊓ (U ⊓ V)
    let f := transition (U := T) (V := W) inf_le_left
    have ht := (hu T (inf_le_right.trans inf_le_left)).eq (hv T (inf_le_right.trans inf_le_right))
    have ht' := congrArg (Subgroup.map f.toMonoidHom) ht
    rw [map_map, map_map] at ht'
    exact ht'
  ext x
  change x ∈ (K : Set G) ↔ x ∈ (R : Set G)
  rw [mem_closed_iff_forall_openNormal_quotient hk.isClosed,
    mem_closed_iff_forall_openNormal_quotient hr.isClosed]
  exact forall_congr' fun W ↦ Set.ext_iff.mp (congrArg SetLike.coe (he W)) _

end ProCGroups.IsIsolatedSubgroup
