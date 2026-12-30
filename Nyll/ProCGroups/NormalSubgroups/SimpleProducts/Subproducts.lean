/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.NormalSubgroups.SimpleProducts.Splitting

/-!
# Closed normal subgroups of products of simple groups

Restricting the coordinate projections to a closed normal subgroup K
gives maps that are trivial or surjective. Select a maximal independent
family of these restrictions. It identifies K with a subproduct and the
quotient with the complementary subproduct.
-/

@[expose] public section

namespace ProCGroups.NormalSubgroups.SimpleProduct

variable {ι : Type*} {S : ι → Type*} [∀ i, Group (S i)] [∀ i, TopologicalSpace (S i)]
  {K : Subgroup (∀ i, S i)} {t : Set ι}

/-- A set of coordinates identifying the subgroup with the whole subproduct. -/
def ProjectsBijectively (K : Subgroup (∀ i, S i)) (t : Set ι) : Prop :=
  Function.Bijective ((project S t).comp (ContinuousMonoidHom.subtype K))

variable [∀ i, T2Space (S i)] [∀ i, CompactSpace (S i)]

/-- The subgroup is topologically isomorphic to its determining subproduct. -/
noncomputable def ProjectsBijectively.equiv (h : ProjectsBijectively K t)
    (hc : IsClosed (K : Set (∀ i, S i))) : K ≃ₜ* ∀ i : t, S i.val :=
  restrictEquiv (f := project S t) hc h

variable [K.Normal]

/-- The quotient is the product of the factors on the complementary indices. -/
noncomputable def ProjectsBijectively.quotientEquiv [∀ i, IsTopologicalGroup (S i)]
    (h : ProjectsBijectively K t)
    (hc : IsClosed (K : Set (∀ i, S i))) : ((∀ i, S i) ⧸ K) ≃ₜ* ∀ i : ↥(tᶜ), S i.val := by
  have he : (project S t).toMonoidHom.ker = supported S tᶜ := by
    rw [supported, compl_compl]
  have hl : Nonempty ((project S t).toMonoidHom.ker ≃ₜ* ∀ i : ↥(tᶜ), S i.val) := by
    rw [he]
    exact ⟨supportedEquiv S tᶜ⟩
  exact (kerEquivQuotient (f := project S t) hc h).symm.trans hl.some

variable [∀ i, IsSimpleGroup (S i)]

/-- The coordinates of a simple product admit a subfamily identifying any
given closed normal subgroup with the full subproduct. -/
theorem exists_projectsBijectively (hc : IsClosed (K : Set (∀ i, S i))) :
    ∃ t, ProjectsBijectively K t := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hc.isCompact
  let f (i : ι) := (coord S i).comp (ContinuousMonoidHom.subtype K)
  have hf (i : ι) (x : K) (hx : f i x ≠ 1) : Function.Surjective (f i) :=
    FiniteGroupClass.surjective_restrict_of_simple K (f := (coord S i).toMonoidHom)
      (coord_surjective S i) x.property hx
  have hsep (x : K) (h : ∀ i, f i x = 1) : x = 1 := Subtype.ext (funext h)
  obtain ⟨t, ht⟩ := exists_bijective_partialJointHom hf hsep
  exact ⟨t, ht⟩

/-- **Ribes–Zalesskii, Lemma 8.2.4(d).** A closed normal subgroup of a
product of finite simple groups splits off. The subgroup and the quotient
are products on complementary index sets. The factors may more generally
be compact Hausdorff groups that are algebraically simple. -/
theorem closed_normal_decomposition [∀ i, IsTopologicalGroup (S i)]
    (hc : IsClosed (K : Set (∀ i, S i))) :
    (∃ t : Set ι, Nonempty (K ≃ₜ* ∀ i : t, S i.val) ∧
      Nonempty (((∀ i, S i) ⧸ K) ≃ₜ* ∀ i : ↥(tᶜ), S i.val)) ∧
      Nonempty ((∀ i, S i) ≃ₜ* K × ((∀ i, S i) ⧸ K)) := by
  obtain ⟨t, ht⟩ := exists_projectsBijectively hc
  exact ⟨⟨t, ⟨ht.equiv hc⟩, ⟨ht.quotientEquiv hc⟩⟩,
    ⟨equivProdQuotient (f := project S t) hc ht⟩⟩

end ProCGroups.NormalSubgroups.SimpleProduct
