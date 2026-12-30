/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Profinite.FrattiniIntersections
public import Nyll.ProCGroups.Profinite.Pronilpotent

/-!
# The lower central series and pronilpotence

Closures of the abstract lower central series satisfy the recursion
with closed commutator subgroups. In finite quotients the closures are
invisible. Compactness transfers trivial intersection to termination
in each finite quotient.
-/

@[expose] public section

namespace ProCGroups

open _root_.Subgroup ProC ProC.OpenNormalSubgroup FiniteGroupClass
open scoped commutatorElement

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The closed lower central series, starting with the full group in degree zero. -/
def profiniteLowerCentral (n : ℕ) : Subgroup G :=
  ((⊤ : Subgroup G).lowerCentralSeries n).topologicalClosure

/-- The closed lower central series is descending. -/
theorem profiniteLowerCentral_antitone : Antitone (profiniteLowerCentral G) :=
  fun _ _ h ↦ topologicalClosure_mono ((⊤ : Subgroup G).lowerCentralSeries_antitone h)

/-- The initial term is the full group. -/
theorem profiniteLowerCentral_zero : profiniteLowerCentral G 0 = ⊤ :=
  top_unique (Subgroup.le_topologicalClosure _)

/-- The closed commutator with the entire group gives the next term. -/
theorem profiniteLowerCentral_succ (n : ℕ) :
    profiniteLowerCentral G (n + 1) =
      (⁅profiniteLowerCentral G n, (⊤ : Subgroup G)⁆ : Subgroup G).topologicalClosure := by
  let A := (⊤ : Subgroup G).lowerCentralSeries n
  let B := profiniteLowerCentral G (n + 1)
  have hc : IsClosed (B : Set G) := isClosed_topologicalClosure _
  refine le_antisymm (topologicalClosure_mono
    (commutator_mono_left (Subgroup.le_topologicalClosure A))) ?_
  apply Subgroup.topologicalClosure_minimal _ _ hc
  apply Subgroup.commutator_le.mpr
  intro x hx y hy
  have hf : Continuous (fun a : G ↦ ⁅a, y⁆) := by
    simp only [commutatorElement_def]
    exact ((continuous_id.mul continuous_const).mul continuous_inv).mul continuous_const
  have hsub : (A : Set G) ⊆ (fun a : G ↦ ⁅a, y⁆) ⁻¹' (B : Set G) := fun _ ha ↦
    Subgroup.le_topologicalClosure _ (commutator_mem_commutator ha hy)
  exact closure_minimal hsub (hc.preimage hf) hx

variable {G}

/-- Images in discrete quotients recover the abstract lower central series there. -/
theorem map_profiniteLowerCentral {Q : Type*} [Group Q] [TopologicalSpace Q] [DiscreteTopology Q]
    (f : G →ₜ* Q) (hf : Function.Surjective f) (n : ℕ) :
    (profiniteLowerCentral G n).map f.toMonoidHom = (⊤ : Subgroup Q).lowerCentralSeries n := by
  have he := (⊤ : Subgroup G).map_lowerCentralSeries f.toMonoidHom n
  rw [map_top_of_surjective _ hf] at he
  exact le_antisymm (Subgroup.map_topologicalClosure_le_of_map_le
    f.continuous he.le (isClosed_discrete _)) (he.ge.trans
      (Subgroup.map_mono (Subgroup.le_topologicalClosure _)))

/-- **Ribes–Zalesskii, Exercise 2.3.17.** Pronilpotence is equivalent
to trivial intersection of the closed lower central series. -/
theorem pronilpotent_iff_iInf_lowerCentral_eq_bot [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G] :
    HasOpenNormalBasisInClass nilpotent G ↔ (⨅ n, profiniteLowerCentral G n) = ⊥ := by
  constructor
  · intro h
    apply bot_unique
    intro x hx
    apply Subgroup.mem_bot.mpr
    apply eq_of_forall_quotientProj_eq
    intro U
    have hq : Group.IsNilpotent (G ⧸ (U : Subgroup G)) :=
      (h.hasAllOpenNormalQuotientsInClass_of_basis_of_quotientClosed
        nilpotent_isomClosed nilpotent_quotientClosed U).2
    obtain ⟨n, hn⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.mp hq
    rw [← map_profiniteLowerCentral (quotientProj U) (quotientProj_surjective U) n] at hn
    rw [map_one]
    exact ((Subgroup.map_eq_bot_iff _).mp hn) (Subgroup.mem_iInf.mp hx n)
  · intro h W hw h1
    obtain ⟨U, hu⟩ := exists_openNormalSubgroup_sub_open_nhds_of_one hw h1
    refine ⟨U, hu, inferInstance, Subgroup.nilpotent_iff_lowerCentralSeries.mpr ?_⟩
    obtain ⟨n, hn⟩ := exists_map_eq_map_iInf (H := profiniteLowerCentral G)
      (fun _ ↦ isClosed_topologicalClosure _) (profiniteLowerCentral_antitone G).directed_ge U
    rw [map_profiniteLowerCentral _ (quotientProj_surjective U), h, Subgroup.map_bot] at hn
    exact ⟨n, hn⟩

end ProCGroups
