/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.Subdirect.Kernels
public import Nyll.ProCGroups.Topologies.ContinuousMonoidHom

/-!
# Recovering a quotient epimorphism from a closed subdirect product

The projection of a closed subgroup of a product of compact groups
onto a Hausdorff factor is a quotient map when it is onto.
-/

@[expose] public section

namespace ProCGroups.FreeProC.Characterization

universe u

variable {G H : Type u} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    {R T : Subgroup (G × H)}
    [CompactSpace G] [CompactSpace H] [T2Space G]

namespace IsClosedSubdirect

variable (hR : IsClosedSubdirect R)
    {Q : Type*} [Group Q] [TopologicalSpace Q]

include hR

/-- The map given by the second coordinate descends whenever it kills
the right kernel of the relation. -/
theorem exists_descend (q : H →ₜ* Q) (hle : R.goursatSnd ≤ q.toMonoidHom.ker) :
    ∃ f : G →ₜ* Q, ∀ g h, (g, h) ∈ R → f g = q h := by
  have : CompactSpace R := hR.closed.isClosedEmbedding_subtypeVal.compactSpace
  let π : R →* G := (MonoidHom.fst G H).comp R.subtype
  let ρ : R →* Q := q.toMonoidHom.comp ((MonoidHom.snd G H).comp R.subtype)
  have hp : Function.Surjective π := hR.surjective_fst
  have hk : π.ker ≤ ρ.ker := by
    rintro ⟨⟨g, h⟩, hx⟩ hg
    change g = 1 at hg
    subst g
    exact hle (Subgroup.mem_goursatSnd.mpr hx)
  let f : G →* Q := π.liftOfSurjective hp ⟨ρ, hk⟩
  have hf (x : R) : f (π x) = ρ x :=
    MonoidHom.liftOfRightInverse_comp_apply π (Function.surjInv hp)
      (Function.rightInverse_surjInv hp) ⟨ρ, hk⟩ x
  have hc : Continuous f := by
    apply (Topology.IsQuotientMap.of_surjective_continuous hp
      (continuous_fst.comp continuous_subtypeVal)).continuous_iff.mpr
    rw [show f ∘ π = ρ from funext hf]
    exact q.continuous.comp (continuous_snd.comp continuous_subtypeVal)
  exact ⟨⟨f, hc⟩, fun g h hx ↦ hf ⟨(g, h), hx⟩⟩

/-- The descended homomorphism is onto and recovers the entire
relation when the right kernel is exactly the kernel of the quotient. -/
theorem exists_epimorphism (q : H →ₜ* Q) (hq : Function.Surjective q)
    (hk : R.goursatSnd = q.toMonoidHom.ker) :
    ∃ f : G →ₜ* Q, Function.Surjective f ∧ ∀ g h, (g, h) ∈ R ↔ f g = q h := by
  obtain ⟨f, hf⟩ := hR.exists_descend q hk.le
  refine ⟨f, ?_, ?_⟩
  · intro x
    obtain ⟨h, rfl⟩ := hq x
    obtain ⟨g, hg⟩ := hR.right h
    exact ⟨g, hf g h hg⟩
  · intro g h
    refine ⟨hf g h, ?_⟩
    intro he
    obtain ⟨y, hy⟩ := hR.left g
    have hm : y⁻¹ * h ∈ R.goursatSnd := by
      rw [hk]
      change q (y⁻¹ * h) = 1
      rw [map_mul, map_inv, ← he, hf g y hy, inv_mul_cancel]
    have hp := R.mul_mem hy (Subgroup.mem_goursatSnd.mp hm)
    simpa only [Prod.mul_def, mul_one, mul_inv_cancel_left] using hp

end IsClosedSubdirect

end ProCGroups.FreeProC.Characterization
