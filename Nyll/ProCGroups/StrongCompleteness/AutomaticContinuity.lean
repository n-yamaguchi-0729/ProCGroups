/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.ProC.OpenNormalSubgroups.Separation
public import Nyll.ProCGroups.Topologies.ContinuousMonoidHom

/-!
# Strong completeness and automatic continuity

For profinite groups, openness of subgroups of finite index is
equivalent to automatic continuity of abstract homomorphisms to
profinite groups. One can test the property on finite quotients.
-/

@[expose] public section

namespace ProCGroups

open ProC

universe u v

/-- A topological group is strongly complete if all abstract
subgroups of finite index are open. -/
def IsStronglyComplete (G : Type u) [Group G] [TopologicalSpace G] : Prop :=
  ∀ (H : Subgroup G) [H.FiniteIndex], IsOpen (H : Set G)

namespace IsStronglyComplete

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- It suffices to test strong completeness on normal subgroups. -/
theorem of_normal (h : ∀ (N : Subgroup G) [N.Normal] [N.FiniteIndex], IsOpen (N : Set G)) :
    IsStronglyComplete G := by
  intro H _
  exact Subgroup.isOpen_mono H.normalCore_le (h H.normalCore)

/-- It suffices to test openness of kernels of abstract finite quotients. -/
theorem of_surjective (h : ∀ {A : Type u} [Group A] [Finite A] (f : G →* A),
    Function.Surjective f → IsOpen (f.ker : Set G)) : IsStronglyComplete G := by
  apply of_normal
  intro N _ _
  have ho := h (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)
  rwa [QuotientGroup.ker_mk'] at ho

omit [IsTopologicalGroup G] in
/-- Every map to a finite group has open kernel. -/
theorem isOpen_ker (h : IsStronglyComplete G) {A : Type v} [Group A] [Finite A]
    (f : G →* A) : IsOpen (f.ker : Set G) :=
  h f.ker

/-- **Ribes–Zalesskii, Exercise 4.2.14(c).** Every abstract homomorphism
from a strongly complete group to a profinite group is continuous. -/
theorem continuous (h : IsStronglyComplete G)
    {A : Type v} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [CompactSpace A] [TotallyDisconnectedSpace A] (f : G →* A) : Continuous f := by
  apply continuous_of_continuousAt_one f
  rw [ContinuousAt, map_one, Filter.tendsto_def]
  intro W hw
  obtain ⟨V, hvw, hv, h1⟩ := mem_nhds_iff.mp hw
  obtain ⟨U, hu⟩ := exists_openNormalSubgroup_sub_open_nhds_of_one hv h1
  let q := (QuotientGroup.mk' (U : Subgroup A)).comp f
  apply Filter.mem_of_superset ((h.isOpen_ker q).mem_nhds q.ker.one_mem)
  exact fun x hx ↦ hvw (hu ((QuotientGroup.eq_one_iff (f x)).mp hx))

/-- A profinite group's topology is determined by its abstract group
structure when it is strongly complete. -/
theorem homeomorph_of_bijective [CompactSpace G] (h : IsStronglyComplete G)
    {A : Type v} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [CompactSpace A] [T2Space A] [TotallyDisconnectedSpace A] (e : G ≃* A) :
    ∃ φ : G ≃ₜ* A, φ.toMulEquiv = e := by
  exact ⟨ContinuousMulEquiv.ofBijectiveCompactToT2 e.toMonoidHom
    (h.continuous e.toMonoidHom) e.bijective, MulEquiv.ext fun _ ↦ rfl⟩

end IsStronglyComplete

end ProCGroups
