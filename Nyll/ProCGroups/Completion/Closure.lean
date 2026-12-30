/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Completion.ProCTopology
public import Nyll.ProCGroups.ProC.OpenNormalSubgroups.ClosedAndCosets

/-!
# Closure and residuality for the pro-C topology

The intersection definition for subgroup closure agrees with the
ordinary topological closure, even for non-Hausdorff sources.
-/

@[expose] public section

namespace ProCGroups.Completion

open FiniteGroupClass ProC

universe u

variable {C : FiniteGroupClass.{u}} (hC : C.Formation) {G : Type u} [Group G]

/-- **Ribes–Zalesskii, Lemma 3.1.2(b).** For the full pro-`C` topology
the closure of any subgroup is the intersection of its open overgroups. -/
theorem closure_proCTopology (K : Subgroup G) :
    @closure G (proCTopology hC G) (K : Set G) = ↑(hC.quotients.proCClosure K) := by
  let := proCTopology hC G
  have := proCTopology_isTopologicalGroup hC G
  let ι := canonicalHom hC G
  apply Set.Subset.antisymm
  · intro x hx
    apply Subgroup.mem_sInf.mpr
    intro L hl
    exact closure_minimal (show (K : Set G) ⊆ L from hl.2)
      (L.isClosed_of_isOpen ((isOpen_proCTopology_iff hC L).mpr hl.1)) hx
  · intro x hx
    rw [(Topology.IsInducing.induced ι).closure_eq_preimage_closure_image]
    let D := (K.map ι).topologicalClosure
    change ι x ∈ D
    have he := closedSubgroup_eq_sInf_open (G := proCCompletion C hC G)
      ⟨D, Subgroup.isClosed_topologicalClosure (K.map ι)⟩
    change D = sInf {N : Subgroup (proCCompletion C hC G) |
      IsOpen (N : Set (proCCompletion C hC G)) ∧ D ≤ N} at he
    rw [he, Subgroup.mem_sInf]
    intro N hn
    have ho : hC.quotients.IsOpenSubgroup (N.comap ι) :=
      (isOpen_proCTopology_iff hC _).mp (hn.1.preimage continuous_induced_dom)
    have hl : K ≤ N.comap ι :=
      Subgroup.map_le_iff_le_comap.mp ((Subgroup.le_topologicalClosure _).trans hn.2)
    exact Subgroup.mem_sInf.mp hx (N.comap ι) ⟨ho, hl⟩

/-- Algebraic closedness in the quotient formation is equivalent to
closedness for the induced topology. -/
theorem isClosed_proCTopology_iff (K : Subgroup G) :
    @IsClosed G (proCTopology hC G) (K : Set G) ↔ hC.quotients.IsClosedSubgroup K := by
  let := proCTopology hC G
  rw [← closure_eq_iff_isClosed, closure_proCTopology]
  exact SetLike.coe_set_eq

/-- Pullback of the closure of a subgroup in its completion. -/
theorem comap_closure_map (K : Subgroup G) :
    (K.map (canonicalHom hC G)).topologicalClosure.comap (canonicalHom hC G) =
      hC.quotients.proCClosure K := by
  let := proCTopology hC G
  apply SetLike.ext'
  rw [← closure_proCTopology]
  exact ((Topology.IsInducing.induced (canonicalHom hC G)).closure_eq_preimage_closure_image
    (K : Set G)).symm

/-- The kernel consists precisely of the elements in the closure of one. -/
theorem ker_canonicalHom (G : Type u) [Group G] :
    (canonicalHom hC G).ker = hC.quotients.proCClosure ⊥ := by
  rw [← comap_closure_map, Subgroup.map_bot]
  have he : (⊥ : Subgroup (proCCompletion C hC G)).topologicalClosure = ⊥ :=
    bot_unique (Subgroup.topologicalClosure_minimal _ le_rfl isClosed_singleton)
  rw [he]
  rfl

/-- An abstract group embeds in its pro-`C` completion precisely when
it is residually `C`. -/
theorem injective_canonicalHom_iff (G : Type u) [Group G] :
    Function.Injective (canonicalHom hC G) ↔ hC.quotients.IsResiduallyC (G := G) := by
  rw [← MonoidHom.ker_eq_bot_iff, ker_canonicalHom]
  rfl

/-- The full pro-`C` topology is Hausdorff precisely for residually `C` groups. -/
theorem t2Space_proCTopology_iff (G : Type u) [Group G] :
    @T2Space G (proCTopology hC G) ↔ hC.quotients.IsResiduallyC (G := G) := by
  let := proCTopology hC G
  rw [← injective_canonicalHom_iff]
  have hi := Topology.IsInducing.induced (canonicalHom hC G)
  exact ⟨fun _ ↦ hi.injective, fun hinj ↦ T2Space.of_injective_continuous hinj hi.continuous⟩

end ProCGroups.Completion
