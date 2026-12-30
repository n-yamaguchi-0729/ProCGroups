/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/
module

public import Nyll.ProCGroups.CrowellExactSequence.Applications.ProPGeneratorNormalizer

/-! # All arithmetic normalizer elements have the prescribed cyclotomic action

Chosen cyclotomic lifts of every Galois label suffice once the actual geometric
inertia subgroup is self-normalizing. An arbitrary normalizing lift differs
from the chosen one by inertia, whose action on itself is trivial.
-/

@[expose] public section

namespace ProCGroups

/-- Self-normalization in the actual geometric kernel promotes chosen labeled
lifts to the required equation for every actual arithmetic normalizer element. -/
theorem normalizer_action_of_geometric_self_normalizing
    {A H Γ T : Type*} [Group A] [Group H] [Group Γ] [CommGroup T]
    (q : A →* Γ) (ι : H →* A) (hι : Function.Injective ι)
    (hrange : ι.range = q.ker) (psi : T →* H)
    (hself : Subgroup.normalizer (psi.range : Set H) = psi.range)
    (χ : Γ → T → T)
    (hlifts : ∀ σ : Γ, ∃ a : A,
      a ∈ Subgroup.normalizer (psi.range.map ι : Set A) ∧ q a = σ ∧
      ∀ t, ι (psi (χ σ t)) = a * ι (psi t) * a⁻¹) :
    ∀ γ ∈ Subgroup.normalizer (psi.range.map ι : Set A), ∀ t,
      ι (psi (χ (q γ) t)) = γ * ι (psi t) * γ⁻¹ := by
  intro γ hγ t
  obtain ⟨a, ha, hqa, haction⟩ := hlifts (q γ)
  have hdker : γ * a⁻¹ ∈ q.ker := by
    change q (γ * a⁻¹) = 1
    rw [map_mul, map_inv, hqa, mul_inv_cancel]
  have hdnormalizer : γ * a⁻¹ ∈ Subgroup.normalizer (psi.range.map ι : Set A) :=
    (Subgroup.normalizer (psi.range.map ι : Set A)).mul_mem hγ
      ((Subgroup.normalizer (psi.range.map ι : Set A)).inv_mem ha)
  obtain ⟨h, hh⟩ := hrange.ge hdker
  have hcomap : (psi.range.map ι).comap ι = psi.range := by
    ext x
    constructor
    · rintro ⟨y, hy, hyx⟩
      exact hι hyx ▸ hy
    · intro hx
      exact ⟨x, hx, rfl⟩
  have hhN : ι h ∈ Subgroup.normalizer (psi.range.map ι : Set A) := by
    rw [hh]
    exact hdnormalizer
  have hn : h ∈ Subgroup.normalizer (((psi.range.map ι).comap ι) : Set H) :=
    Subgroup.le_normalizer_comap (H := psi.range.map ι) ι hhN
  have hin : h ∈ psi.range := by
    rw [hcomap, hself] at hn
    exact hn
  obtain ⟨s, hs⟩ := hin
  have hcomm : Commute (ι h) (ι (psi (χ (q γ) t))) := by
    rw [← hs]
    exact (Commute.all s (χ (q γ) t)).map (ι.comp psi)
  symm
  calc
    γ * ι (psi t) * γ⁻¹ =
        (γ * a⁻¹) * (a * ι (psi t) * a⁻¹) * (γ * a⁻¹)⁻¹ := by group
    _ = ι h * ι (psi (χ (q γ) t)) * (ι h)⁻¹ := by rw [← hh, ← haction t]
    _ = ι (psi (χ (q γ) t)) := by
      rw [hcomm.eq, mul_assoc, mul_inv_cancel, mul_one]

end ProCGroups
