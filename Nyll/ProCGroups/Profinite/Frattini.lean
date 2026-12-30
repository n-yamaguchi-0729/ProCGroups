/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.ProP.BurnsideBasis
public import Nyll.ProCGroups.Topologies.ContinuousMonoidHom

/-!
# Frattini subgroups of profinite groups

We use the existing definition by finite quotient tests. For a compact
group this agrees with the intersection of the maximal open subgroups.
Quotient maps with kernel in the Frattini subgroup preserve it exactly.
-/

@[expose] public section

open ClassFieldTower.ProP

namespace ProCGroups.Frattini

open ProC ProC.OpenNormalSubgroup

variable {G H : Type*} [Group G] [Group H]

/-- A maximal subgroup containing the kernel of a surjection maps to a
maximal subgroup. -/
theorem isCoatom_map_of_ker_le {f : G →* H} (hf : Function.Surjective f)
    {M : Subgroup G} (hM : IsCoatom M) (hk : f.ker ≤ M) : IsCoatom (M.map f) := by
  constructor
  · intro h
    apply hM.1
    rw [← Subgroup.comap_map_eq_self hk, h, Subgroup.comap_top]
  · intro N hN
    apply Subgroup.comap_injective hf
    rw [Subgroup.comap_top]
    apply hM.2
    rw [← Subgroup.comap_lt_comap_of_surjective hf, Subgroup.comap_map_eq_self hk] at hN
    exact hN

variable [TopologicalSpace G] [TopologicalSpace H]

/-- Normality follows already from the finite quotient definition. -/
instance profiniteFrattini_normal : (profiniteFrattini G).Normal := by
  unfold profiniteFrattini
  exact Subgroup.normal_iInf_normal fun _ ↦ Subgroup.normal_comap _

variable [IsTopologicalGroup G]

/-- The profinite Frattini subgroup is closed. -/
theorem isClosed_profiniteFrattini : IsClosed (profiniteFrattini G : Set G) := by
  have he : (profiniteFrattini G : Set G) = ⋂ U : OpenNormalSubgroup G,
      quotientProj U ⁻¹' (frattini (G ⧸ (U : Subgroup G)) : Set (G ⧸ (U : Subgroup G))) := by
    ext
    rw [Set.mem_iInter]
    exact mem_profiniteFrattini_iff
  rw [he]
  exact isClosed_iInter fun U ↦ (isClosed_discrete _).preimage (quotientProj U).continuous

variable [CompactSpace G]

/-- The definition used in Ribes–Zalesskii, §2.8, in terms of maximal open
subgroups. Every overgroup of an open subgroup is open. -/
theorem mem_iff_forall_maximal_open {x : G} :
    x ∈ profiniteFrattini G ↔
      ∀ M : Subgroup G, IsOpen (M : Set G) → IsCoatom M → x ∈ M := by
  constructor
  · intro hx M hopen hM
    let U := OpenNormalSubgroup.normalCore (⟨M, hopen⟩ : OpenSubgroup G)
    let q := QuotientGroup.mk' (U : Subgroup G)
    have hk : q.ker ≤ M := by
      rw [show q.ker = (U : Subgroup G) from QuotientGroup.ker_mk' _]
      exact OpenNormalSubgroup.normalCore_le ⟨M, hopen⟩
    have hm := isCoatom_map_of_ker_le (QuotientGroup.mk'_surjective _) hM hk
    have hx' : x ∈ (M.map q).comap q :=
      frattini_le_coatom hm (mem_profiniteFrattini_iff.mp hx U)
    rwa [Subgroup.comap_map_eq_self hk] at hx'
  · intro hx
    apply mem_profiniteFrattini_iff.mpr
    intro U
    rw [frattini, Order.radical]
    simp only [Subgroup.mem_iInf]
    intro N hN
    exact hx (N.comap (quotientProj U).toMonoidHom)
      ((isOpen_discrete _).preimage (quotientProj U).continuous)
      (Subgroup.isCoatom_comap_of_surjective (quotientProj_surjective U) hN)

variable [IsTopologicalGroup H] [CompactSpace H]

/-- **Ribes–Zalesskii, Proposition 2.8.2(b).** The image of the Frattini
subgroup under a continuous epimorphism lies in the Frattini subgroup. -/
theorem map_le_of_surjective (f : G →ₜ* H) (hf : Function.Surjective f) :
    (profiniteFrattini G).map f.toMonoidHom ≤ profiniteFrattini H := by
  rintro _ ⟨x, hx, rfl⟩
  apply mem_iff_forall_maximal_open.mpr
  intro M hopen hM
  exact mem_iff_forall_maximal_open.mp hx (M.comap f.toMonoidHom)
    (hopen.preimage f.continuous) (Subgroup.isCoatom_comap_of_surjective hf hM)

/-- A Frattini kernel is exactly what is needed for equality under pullback. -/
theorem comap_eq_of_ker_le [T2Space H] (f : G →ₜ* H) (hf : Function.Surjective f)
    (hk : f.toMonoidHom.ker ≤ profiniteFrattini G) :
    (profiniteFrattini H).comap f.toMonoidHom = profiniteFrattini G := by
  refine le_antisymm ?_ (Subgroup.map_le_iff_le_comap.mp (map_le_of_surjective f hf))
  intro x hx
  apply mem_iff_forall_maximal_open.mpr
  intro M hopen hM
  have hker : f.toMonoidHom.ker ≤ M :=
    fun _ hy ↦ mem_iff_forall_maximal_open.mp (hk hy) M hopen hM
  rw [← Subgroup.comap_map_eq_self hker]
  exact mem_iff_forall_maximal_open.mp (show f x ∈ profiniteFrattini H from hx)
    (M.map f.toMonoidHom)
    (ContinuousMonoidHom.isOpenMap_of_surjective_compact_t2 f hf _ hopen)
    (isCoatom_map_of_ker_le hf hM hker)

/-- **Ribes–Zalesskii, Proposition 2.8.2(a)** for any continuous surjection
whose kernel lies in the Frattini subgroup. -/
theorem map_eq_of_ker_le [T2Space H] (f : G →ₜ* H) (hf : Function.Surjective f)
    (hk : f.toMonoidHom.ker ≤ profiniteFrattini G) :
    (profiniteFrattini G).map f.toMonoidHom = profiniteFrattini H := by
  rw [← comap_eq_of_ker_le f hf hk, Subgroup.map_comap_eq_self_of_surjective hf]

end ProCGroups.Frattini
