/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Profinite.Frobenius
public import Nyll.ProCGroups.FiniteGroups.FrobeniusQuotientComplement

/-!
# Images of complements in finite Frobenius groups

Two successive quotient maps between finite Frobenius groups cannot
both map a Frobenius complement onto their entire target.
-/

@[expose] public section

namespace ProCGroups

open _root_.Subgroup ProC.OpenNormalSubgroup

variable {G Q R : Type*} [Group G] [Group Q] [Group R]
  {H : Subgroup G} {K : Subgroup Q} {L : Subgroup R} {σ : Set ℕ}

/-- A finite Hall subgroup is a profinite Hall subgroup for the
discrete topology. -/
theorem IsFiniteHall.profinite [TopologicalSpace G] [DiscreteTopology G] [Finite G]
    (h : IsFiniteHall σ H) : IsProfiniteHall σ H :=
  (isProfiniteHall_iff (isClosed_discrete _)).mpr fun U ↦
    h.map _ (quotientProj_surjective U)

/-- In finite groups the Hall condition follows from isolation. -/
theorem isProfiniteFrobenius_iff_isolated [TopologicalSpace G]
    [DiscreteTopology G] [Finite G] :
    IsProfiniteFrobenius G ↔ ∃ H : Subgroup G, IsIsolatedSubgroup H :=
  ⟨fun ⟨_, H, _, hi⟩ ↦ ⟨H, hi⟩, fun ⟨H, hi⟩ ↦ ⟨_, H, hi.isFiniteHall.profinite, hi⟩⟩

namespace IsIsolatedSubgroup

/-- Transport an isolated subgroup across a group isomorphism. -/
theorem map_equiv (h : IsIsolatedSubgroup H) (e : G ≃* Q) :
    IsIsolatedSubgroup (H.map e.toMonoidHom) := by
  refine ⟨(map_eq_bot_iff_of_injective _ e.injective).not.mpr h.ne_bot, ?_, ?_⟩
  · intro he
    apply h.ne_top
    refine top_unique fun x _ ↦
      (mem_map_iff_mem (f := e.toMonoidHom) e.injective).mp ?_
    rw [he]
    exact mem_top _
  · rintro _ g ⟨x, hx, rfl⟩ hn hm
    obtain ⟨y, rfl⟩ := e.surjective g
    refine mem_map_of_mem _ (h.conjugator hx (fun he ↦ hn (he ▸ map_one _)) ?_)
    apply (mem_map_iff_mem (f := e.toMonoidHom) e.injective).mp
    rw [map_mul, map_mul, map_inv]
    exact hm

/-- A proper image in a finite quotient has the original cardinality. -/
theorem card_map_eq_of_ne_top [Finite G] [TopologicalSpace G] [DiscreteTopology G]
    [TopologicalSpace Q] [T2Space Q] (h : IsIsolatedSubgroup H) (f : G →ₜ* Q)
    (hf : Function.Surjective f) (ht : H.map f.toMonoidHom ≠ ⊤) :
    Nat.card (H.map f.toMonoidHom) = Nat.card H := by
  have hi := h.injective_of_map_ne_top h.isFiniteHall.profinite f hf ht
  exact (Nat.card_congr (Equiv.ofBijective (f.toMonoidHom.subgroupMap H)
    ⟨fun _ _ he ↦ hi (congrArg Subtype.val he), f.toMonoidHom.subgroupMap_surjective H⟩)).symm

/-- If a Frobenius complement covers a Frobenius quotient, no
Frobenius complement at the next stage can cover the source. -/
theorem not_surjective_twice [Finite G] (h : IsIsolatedSubgroup H)
    (hk : IsIsolatedSubgroup K) (hl : IsIsolatedSubgroup L) (f : G →* Q) (g : Q →* R)
    (he : K.map g = ⊤) : H.map f ≠ ⊤ := by
  intro hf
  have hs : Function.Surjective (f.comp H.subtype) := by
    rwa [← MonoidHom.range_eq_top, MonoidHom.range_comp, range_subtype]
  have := h.isCyclic_of_frobenius_quotient _ hs hk
  have hg : Function.Surjective (g.comp K.subtype) := by
    rwa [← MonoidHom.range_eq_top, MonoidHom.range_comp, range_subtype]
  exact hl.not_isMulCommutative (isCyclic_of_surjective _ hg).isMulCommutative

end IsIsolatedSubgroup

end ProCGroups
