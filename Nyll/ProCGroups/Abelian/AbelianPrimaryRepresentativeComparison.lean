/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.FiniteQuotientDescent
public import Nyll.ProCGroups.Abelian.MaximalAbelianProP
public import Nyll.ProCGroups.Abelian.PrimaryDetection
public import Nyll.ProCGroups.Topologies.ContinuousMulEquiv

/-! # Comparing full abelianizations on the same primary representatives -/

@[expose] public section

noncomputable section

open ProCGroups ProCGroups.ProC

namespace ProCGroups.Abelian

universe u

/-- Two surjections from a common source have the same full topological
abelianization if the original representatives agree at every prime. -/
theorem exists_abelianEquiv_of_primaryRepresentativeComparison
    {P G H : Type u} [Group P] [TopologicalSpace P] [CompactSpace P]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace H] [T2Space H] [TotallyDisconnectedSpace H]
    (f : P →ₜ* G) (g : P →ₜ* H) (hf : Function.Surjective f) (hg : Function.Surjective g)
    (h : ∀ (ℓ : ℕ) [Fact ℓ.Prime],
      ∃ E : AbelianProPQuotient ℓ G ≃ₜ* AbelianProPQuotient ℓ H,
        ∀ x, E (AbelianProPQuotient.mk ℓ G (f x)) = AbelianProPQuotient.mk ℓ H (g x)) :
    ∃ A : TopologicalAbelianization G ≃ₜ* TopologicalAbelianization H,
      ∀ x, A (TopologicalAbelianization.mk G (f x)) = TopologicalAbelianization.mk H (g x) := by
  let : TotallyDisconnectedSpace (TopologicalAbelianization G) :=
    totallyDisconnectedSpace_quotient_closedNormal
      (Subgroup.closedCommutator G) (Subgroup.isClosed_closedCommutator G)
  let : TotallyDisconnectedSpace (TopologicalAbelianization H) :=
    totallyDisconnectedSpace_quotient_closedNormal
      (Subgroup.closedCommutator H) (Subgroup.isClosed_closedCommutator H)
  let s := (TopologicalAbelianization.mkₜ G).comp f
  let t := (TopologicalAbelianization.mkₜ H).comp g
  have hs := (TopologicalAbelianization.surjective_mk G).comp hf
  have ht := (TopologicalAbelianization.surjective_mk H).comp hg
  have hker : s.toMonoidHom.ker = t.toMonoidHom.ker := by
    ext x
    change s x = 1 ↔ t x = 1
    constructor
    · intro hx
      apply eq_one_of_forall_primaryQuotient (t x)
      intro ℓ _
      obtain ⟨E, hE⟩ := h ℓ
      have hfx : AbelianProPQuotient.mk ℓ G (f x) = 1 := by
        change QuotientGroup.mk' _ (s x) = 1
        rw [hx, map_one]
      change AbelianProPQuotient.mk ℓ H (g x) = 1
      exact (hE x).symm.trans ((congrArg E hfx).trans (map_one E))
    · intro hx
      apply eq_one_of_forall_primaryQuotient (s x)
      intro ℓ _
      obtain ⟨E, hE⟩ := h ℓ
      have hgx : AbelianProPQuotient.mk ℓ H (g x) = 1 := by
        change QuotientGroup.mk' _ (t x) = 1
        rw [hx, map_one]
      change AbelianProPQuotient.mk ℓ G (f x) = 1
      exact E.injective ((hE x).trans (hgx.trans (map_one E).symm))
  obtain ⟨a, ha, _⟩ := existsUnique_continuous_factor_of_ker_le s hs t hker.le
  have ha₀ (x : P) : a (s x) = t x := DFunLike.congr_fun ha x
  have haBij : Function.Bijective a := by
    constructor
    · apply (injective_iff_map_eq_one a).mpr
      intro z hz
      obtain ⟨x, rfl⟩ := hs z
      have hx : x ∈ t.toMonoidHom.ker := (ha₀ x).symm.trans hz
      change x ∈ s.toMonoidHom.ker
      rw [hker]
      exact hx
    · intro z
      obtain ⟨x, rfl⟩ := ht z
      exact ⟨s x, ha₀ x⟩
  let A := ContinuousMulEquiv.ofBijectiveCompactToT2 a.toMonoidHom a.continuous haBij
  exact ⟨A, ha₀⟩

end ProCGroups.Abelian
