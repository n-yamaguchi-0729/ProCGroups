/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.NormalSubgroups.SimpleQuotients.MaximalFamilies
public import Nyll.ProCGroups.FiniteGroups.SimpleProducts
public import Nyll.ProCGroups.Order.ProcyclicQuotients

/-!
# Independent subfamilies of simple quotients

A simple quotient outside a maximal independent subfamily vanishes on
its common kernel. The subfamily therefore cuts out exactly the kernel
of the full family, while the induced map is onto the whole subproduct.
-/

@[expose] public section

namespace ProCGroups.NormalSubgroups

variable {ι G : Type*} [Group G] [TopologicalSpace G]
  {S : ι → Type*} [∀ i, Group (S i)] [∀ i, TopologicalSpace (S i)]
  [∀ i, IsSimpleGroup (S i)] {f : ∀ i, G →ₜ* S i} {t : Set ι}

/-- Adjoin a simple quotient nontrivial on the common kernel. -/
theorem IndependentQuotients.insert (h : IndependentQuotients f t) {i : ι}
    (hi : Function.Surjective (f i)) {x : G} (hx : x ∈ (partialJointHom f t).toMonoidHom.ker)
    (hne : f i x ≠ 1) : IndependentQuotients f (insert i t) := by
  intro y
  obtain ⟨g, hg⟩ := h y
  obtain ⟨a, ha⟩ := FiniteGroupClass.surjective_restrict_of_simple _
    (f := (f i).toMonoidHom) hi hx hne (y i * (f i g)⁻¹)
  refine ⟨(a : G) * g, ?_⟩
  intro j hj
  rw [map_mul]
  rcases Set.mem_insert_iff.mp hj with rfl | hj
  · change f j a = y j * (f j g)⁻¹ at ha
    rw [ha, inv_mul_cancel_right]
  · rw [(mem_ker_partialJointHom f t _).mp a.property j hj, one_mul, hg j hj]

/-- A maximal independent subfamily has the full common kernel. This
also applies when some coordinates are trivial. -/
theorem ker_eq_of_maximal (hf : ∀ i x, f i x ≠ 1 → Function.Surjective (f i))
    (h : Maximal (IndependentQuotients f) t) :
    (partialJointHom f t).toMonoidHom.ker = (jointHom f).toMonoidHom.ker := by
  ext x
  rw [mem_ker_jointHom]
  refine ⟨fun hx i ↦ ?_, fun hx ↦ (mem_ker_partialJointHom _ _ _).mpr fun i _ ↦ hx i⟩
  by_contra hne
  have hi := h.2 (h.1.insert (hf i x hne) hx hne) (Set.subset_insert i t)
  exact hne ((mem_ker_partialJointHom f t x).mp hx i (hi (Set.mem_insert i t)))

variable [CompactSpace G] [∀ i, T1Space (S i)]

/-- **Ribes–Zalesskii, Lemma 8.2.2.** A prescribed surjective subproduct
extends to one retaining the full kernel. -/
theorem exists_independent_extension (hf : ∀ i, Function.Surjective (f i))
    (ht : IndependentQuotients f t) :
    ∃ u, t ⊆ u ∧ Function.Surjective (partialJointHom f u) ∧
      (partialJointHom f u).toMonoidHom.ker = (jointHom f).toMonoidHom.ker := by
  obtain ⟨u, hu, hmax⟩ := ht.exists_maximal
  exact ⟨u, hu, hmax.1.surjective, ker_eq_of_maximal (fun i _ _ ↦ hf i) hmax⟩

/-- A separating family of simple quotients has a bijective subproduct. -/
theorem exists_bijective_partialJointHom (hf : ∀ i x, f i x ≠ 1 → Function.Surjective (f i))
    (hsep : ∀ x, (∀ i, f i x = 1) → x = 1) :
    ∃ u, Function.Bijective (partialJointHom f u) := by
  obtain ⟨u, _, h⟩ := (independentQuotients_empty (f := f)).exists_maximal
  have hk := ker_eq_of_maximal hf h
  refine ⟨u, (injective_iff_map_eq_one _).mpr ?_, h.1.surjective⟩
  intro x hx
  exact hsep x ((mem_ker_jointHom f _).mp (hk ▸ hx))

/-- If every map is needed to cut out the common kernel, then
the whole family is independent. -/
theorem surjective_jointHom_of_irredundant (hf : ∀ i, Function.Surjective (f i))
    (hind : ∀ i, ∃ x, f i x ≠ 1 ∧ ∀ j, j ≠ i → f j x = 1) :
    Function.Surjective (jointHom f) := by
  obtain ⟨t, _, ht, hk⟩ := exists_independent_extension hf independentQuotients_empty
  have he : t = Set.univ := by
    refine Set.eq_univ_of_forall fun i ↦ ?_
    by_contra hi
    obtain ⟨x, hne, hx⟩ := hind i
    have hxt := (mem_ker_partialJointHom f t x).mpr
      fun j hj ↦ hx j (fun h ↦ hi (h ▸ hj))
    rw [hk, mem_ker_jointHom] at hxt
    exact hne (hxt i)
  subst t
  exact independentQuotients_univ_iff.mp (independentQuotients_iff.mpr ht)

end ProCGroups.NormalSubgroups
