/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGroups.Classes
public import Nyll.ProCGroups.Topologies.FullSubgroupTopology.QuotientVariety

/-!
# The abstract pro-C topology attached to a formation

We specialize the existing quotient-formation API to normal subgroups
with quotient in a specified class of finite groups.
-/

@[expose] public section

namespace ProCGroups.FiniteGroupClass

open Topologies

universe u

variable {C : FiniteGroupClass.{u}} {G H : Type u} [Group G] [Group H]

/-- A quotient-closed class is stable under surjective homomorphisms. -/
theorem QuotientClosed.of_surjective (hC : C.QuotientClosed) {f : G →* H}
    (hf : Function.Surjective f) (hG : C G) : C H :=
  C.mem_of_mulEquiv (QuotientGroup.quotientKerEquivOfSurjective f hf) (hC f.ker hG)

/-- The quotient formation underlying the full pro-`C` topology. -/
def Formation.quotients (hC : C.Formation) : QuotientFormation.{u} where
  contains := fun {G} [_] N ↦ ∃ _ : N.Normal, C (G ⧸ N)
  top_mem := by
    intro G _
    exact ⟨inferInstance,
      hC.containsTrivialQuotients.of_subsingleton QuotientGroup.subsingleton_quotient_top⟩
  normal_of_mem := fun h ↦ h.choose
  upward_closed := by
    intro G _ N K hn hle hk
    obtain ⟨_, hn⟩ := hn
    exact ⟨hk, QuotientClosed.of_surjective hC.quotientClosed
      (QuotientGroup.map_surjective_of_surjective N K (MonoidHom.id G)
        (QuotientGroup.mk'_surjective K) hle) hn⟩
  inf_closed := by
    intro G _ N K hn hk
    obtain ⟨_, hn⟩ := hn
    obtain ⟨_, hk⟩ := hk
    exact ⟨inferInstance, hC.quotient_inf_mem N K hn hk⟩

/-- Membership of a kernel can be read off from its range. -/
theorem Formation.contains_ker_iff (hC : C.Formation) (f : G →* H) :
    hC.quotients.contains f.ker ↔ C f.range :=
  ⟨fun h ↦ C.mem_of_mulEquiv (QuotientGroup.quotientKerEquivRange f) h.choose_spec,
    fun h ↦ ⟨inferInstance, C.mem_of_mulEquiv (QuotientGroup.quotientKerEquivRange f).symm h⟩⟩

/-- Pulling back a normal subgroup with quotient in a variety again
gives an admissible quotient kernel. -/
def Variety.quotients (hC : C.Variety) : QuotientVariety.{u} where
  toQuotientFormation := (variety_formation hC C.isomClosed).quotients
  comap_closed := by
    intro G H _ _ f N hn
    obtain ⟨_, hn⟩ := hn
    let g := (QuotientGroup.mk' N).comp f
    have he : g.ker = N.comap f := by
      ext x
      exact QuotientGroup.eq_one_iff (f x)
    rw [← he]
    exact ((variety_formation hC C.isomClosed).contains_ker_iff g).mpr
      (hC.subgroupClosed g.range hn)

/-- **Ribes–Zalesskii, Lemma 3.1.2(a).** A subgroup is open for the full
pro-`C` topology precisely when the quotient by its core belongs to `C`. -/
theorem Formation.isOpenSubgroup_iff (hC : C.Formation) (K : Subgroup G) :
    hC.quotients.IsOpenSubgroup K ↔ C (G ⧸ K.normalCore) :=
  ⟨fun h ↦ (hC.quotients.normalCore_mem_of_open h).choose_spec,
    fun h ↦ ⟨K.normalCore, ⟨inferInstance, h⟩, K.normalCore_le⟩⟩

/-- For normal subgroups the basic kernels are exactly the open ones. -/
theorem Formation.isOpenSubgroup_iff_of_normal (hC : C.Formation) (N : Subgroup G) [N.Normal] :
    hC.quotients.IsOpenSubgroup N ↔ C (G ⧸ N) := by
  constructor
  · rintro ⟨K, hk, hkn⟩
    exact (hC.quotients.upward_closed hk hkn inferInstance).choose_spec
  · exact fun h ↦ ⟨N, ⟨inferInstance, h⟩, le_rfl⟩

end ProCGroups.FiniteGroupClass
