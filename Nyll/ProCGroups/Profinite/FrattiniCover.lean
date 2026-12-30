/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Profinite.FrattiniGeneration
public import Mathlib.Order.Zorn

/-!
# Frattini covers of profinite groups

Given a continuous epimorphism, intersect a chain of closed subgroups
mapping onto the target. Compactness in each fibre makes the intersection
surject as well. A minimal such subgroup gives a Frattini cover.
-/

@[expose] public section

open ClassFieldTower.ProP Set

namespace ProCGroups.Frattini

variable {G H : Type*} [Group G] [Group H]

/-- For a surjection, a subgroup maps onto the codomain precisely when
it generates together with the kernel. -/
private theorem map_eq_top_iff_sup_ker {f : G →* H} (hf : Function.Surjective f)
    (M : Subgroup G) : M.map f = ⊤ ↔ M ⊔ f.ker = ⊤ := by
  rw [← (Subgroup.comap_injective hf).eq_iff, Subgroup.comap_map_eq, Subgroup.comap_top]

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- A surjection has Frattini kernel precisely when no proper closed subgroup
of the domain still maps onto the codomain. -/
theorem ker_le_iff_minimal [TotallyDisconnectedSpace G] (f : G →* H)
    (hf : Function.Surjective f) :
    f.ker ≤ profiniteFrattini G ↔
      ∀ M : Subgroup G, IsClosed (M : Set G) → M.map f = ⊤ → M = ⊤ := by
  constructor
  · intro hk M hc hm
    apply eq_top_of_generates_with_frattini hc hk
    rw [Generation.TopologicallyGenerates, Subgroup.closure_union, Subgroup.closure_eq,
      Subgroup.closure_eq, (map_eq_top_iff_sup_ker hf M).mp hm]
    exact top_unique (Subgroup.le_topologicalClosure _)
  · intro h x hx
    apply mem_iff_forall_maximal_open.mpr
    intro M hopen hM
    by_contra hxm
    apply hM.1
    apply h M (OpenSubgroup.isClosed (⟨M, hopen⟩ : OpenSubgroup G))
    apply (map_eq_top_iff_sup_ker hf M).mpr
    have hx' : x ∈ M ⊔ f.ker := (show f.ker ≤ M ⊔ f.ker from le_sup_right) hx
    exact hM.2 _ (lt_of_le_not_ge le_sup_left (fun hin ↦ hxm (hin hx')))

variable [TopologicalSpace H] [T2Space H]

omit [IsTopologicalGroup G] in
/-- Any closed subgroup mapping onto the target contains a minimal such
closed subgroup. -/
theorem exists_minimal_closed_surjective (f : G →ₜ* H) (M : Subgroup G)
    (hc : IsClosed (M : Set G)) (hm : M.map f.toMonoidHom = ⊤) :
    ∃ K ≤ M, Minimal (fun L : Subgroup G ↦ IsClosed (L : Set G) ∧ L.map f.toMonoidHom = ⊤) K := by
  refine zorn_ge_nonempty₀ {L : Subgroup G | IsClosed (L : Set G) ∧ L.map f.toMonoidHom = ⊤}
    (fun c hsub hchain A ha ↦ ?_) M ⟨hc, hm⟩
  have : Nonempty c := ⟨⟨A, ha⟩⟩
  let K := ⨅ L : c, L.val
  have hk : IsClosed (K : Set G) := by
    rw [show (K : Set G) = ⋂ L : c, (L.val : Set G) by
      ext x
      simp only [K, SetLike.mem_coe, Subgroup.mem_iInf, mem_iInter]]
    exact isClosed_iInter fun L ↦ (hsub L.property).1
  refine ⟨K, ⟨hk, top_unique ?_⟩, fun L hL ↦ iInf_le (fun L : c ↦ L.val) ⟨L, hL⟩⟩
  intro y _
  let T (L : c) := (L.val : Set G) ∩ f ⁻¹' {y}
  have hclosed (L) : IsClosed (T L) :=
    (hsub L.property).1.inter (isClosed_singleton.preimage f.continuous)
  have hnonempty (L) : (T L).Nonempty := by
    have hy : y ∈ L.val.map f.toMonoidHom := by rw [(hsub L.property).2]; exact Subgroup.mem_top _
    obtain ⟨x, hx, he⟩ := hy
    exact ⟨x, hx, he⟩
  have hd : Directed (· ⊇ ·) T := by
    intro L N
    obtain ⟨B, hb, hbl, hbn⟩ := hchain.directedOn _ L.property _ N.property
    exact ⟨⟨B, hb⟩, fun _ hx ↦ ⟨hbl hx.1, hx.2⟩, fun _ hx ↦ ⟨hbn hx.1, hx.2⟩⟩
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    T hd hnonempty (fun L ↦ (hclosed L).isCompact) hclosed
  exact ⟨x, Subgroup.mem_iInf.mpr fun L ↦ (mem_iInter.mp hx L).1,
    (mem_iInter.mp hx ⟨A, ha⟩).2⟩

/-- **Ribes–Zalesskii, Lemma 2.8.15.** A continuous epimorphism of profinite
groups restricts to a Frattini cover on a minimal closed subgroup mapping
onto the target. -/
theorem exists_frattini_cover [T2Space G] [TotallyDisconnectedSpace G]
    (f : G →ₜ* H) (hf : Function.Surjective f) :
    ∃ K : Subgroup G,
      Minimal (fun L : Subgroup G ↦ IsClosed (L : Set G) ∧ L.map f.toMonoidHom = ⊤) K ∧
      (f.toMonoidHom.comp K.subtype).ker ≤ profiniteFrattini K := by
  obtain ⟨K, _, hK⟩ := exists_minimal_closed_surjective f ⊤ isClosed_univ
    (Subgroup.map_top_of_surjective _ hf)
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK.1.1.isCompact
  let p := f.toMonoidHom.comp K.subtype
  have hp : Function.Surjective p := by
    intro y
    have hy : y ∈ K.map f.toMonoidHom := by rw [hK.1.2]; exact Subgroup.mem_top _
    obtain ⟨x, hx, he⟩ := hy
    exact ⟨⟨x, hx⟩, he⟩
  refine ⟨K, hK, (ker_le_iff_minimal p hp).mpr ?_⟩
  intro M hM hm
  have hc : IsClosed (M.map K.subtype : Set G) :=
    (hM.isCompact.image continuous_subtypeVal).isClosed
  have hle : K ≤ M.map K.subtype :=
    hK.2 ⟨hc, by rw [Subgroup.map_map]; exact hm⟩ (Subgroup.map_subtype_le M)
  exact top_unique fun x _ ↦ by
    obtain ⟨a, ha, he⟩ := hle x.property
    exact (Subtype.ext he : a = x) ▸ ha

end ProCGroups.Frattini
