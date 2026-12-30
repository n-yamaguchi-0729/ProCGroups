/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ProCGroups.Abelian.ArithmeticThreeStepCovers

/-! # Repointing the quotients over an isomorphism of base groups -/

public section

universe u v w

namespace ProCGroups.Abelian.MixedAbelianProSigma

open FiniteStepSolvableQuotients

variable {P Q : Type u}
    [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    {Γ : Type v} {Δ : Type w} [Group Γ] [Group Δ] [TopologicalSpace Γ] [TopologicalSpace Δ]
    (p : P →ₜ* Γ) (q : Q →ₜ* Δ) (φ : Δ ≃ₜ* Γ) (b : P ≃ₜ* Q)
    (hb : ∀ x, φ (q (b x)) = p x)

omit [IsTopologicalGroup P] [IsTopologicalGroup Q] in
include hb in
/-- Repointing over possibly different bases identifies the geometric kernels. -/
theorem mem_ker_iff_of_repointing (x : P) :
    x ∈ p.toMonoidHom.ker ↔ b x ∈ q.toMonoidHom.ker := by
  change p x = 1 ↔ q (b x) = 1
  rw [← hb, map_eq_one_iff φ φ.injective]

include hb in
/-- The same path identifies all embedded closed derived subgroups. -/
theorem embeddedDerived_map_of_repointing (n : ℕ) :
    ((topDerivedTop p.toMonoidHom.ker n).map p.toMonoidHom.ker.subtype).map
      b.toMulEquiv.toMonoidHom =
      (topDerivedTop q.toMonoidHom.ker n).map q.toMonoidHom.ker.subtype := by
  let e := subgroupEquivOfMem b p.toMonoidHom.ker q.toMonoidHom.ker
    (mem_ker_iff_of_repointing p q φ b hb)
  apply Subgroup.ext
  intro y
  constructor
  · rintro ⟨x, ⟨d, hd, rfl⟩, rfl⟩
    exact ⟨e d, topDerived_map_le
      (ContinuousMonoidHom.ofClass e) n ⟨d, hd, rfl⟩, rfl⟩
  · rintro ⟨d, hd, rfl⟩
    refine ⟨b.symm d.val, ?_, b.apply_symm_apply d.val⟩
    exact ⟨e.symm d, topDerived_map_le
      (ContinuousMonoidHom.ofClass e.symm) n ⟨d, hd, rfl⟩, rfl⟩

omit [IsTopologicalGroup P] [IsTopologicalGroup Q] in
include hb in
/-- Identification of the geometric kernels as actual subgroups. -/
theorem ker_map_of_repointing :
    p.toMonoidHom.ker.map b.toMulEquiv.toMonoidHom = q.toMonoidHom.ker := by
  apply Subgroup.ext
  intro y
  obtain ⟨x, rfl⟩ := b.surjective y
  rw [← mem_ker_iff_of_repointing p q φ b hb]
  constructor
  · rintro ⟨z, hz, he⟩
    exact b.injective he ▸ hz
  exact fun hx ↦ ⟨x, hx, rfl⟩

end ProCGroups.Abelian.MixedAbelianProSigma
