/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.NormalSubgroups.SimpleProducts.SimpleFactors

/-!
# Cancelling a simple factor

An isomorphism of products of simple groups allows one to match a
prescribed source factor with a target factor and to pass to an
isomorphism of the remaining products.
-/

@[expose] public section

namespace ProCGroups.NormalSubgroups

/-- A continuous isomorphism carrying one normal subgroup to another
induces a continuous isomorphism of the quotients. -/
def quotientCongr {G H : Type*} [Group G] [Group H] [TopologicalSpace G]
    [TopologicalSpace H] (e : G ≃ₜ* H) {K : Subgroup G} {L : Subgroup H}
    [K.Normal] [L.Normal] (he : K.map e.toMonoidHom = L) : G ⧸ K ≃ₜ* H ⧸ L := by
  refine ⟨QuotientGroup.congr K L e.toMulEquiv he, ?_, ?_⟩
  · apply (QuotientGroup.isQuotientMap_mk K).continuous_iff.mpr
    exact QuotientGroup.continuous_mk.comp e.continuous
  · apply (QuotientGroup.isQuotientMap_mk L).continuous_iff.mpr
    exact QuotientGroup.continuous_mk.comp e.symm.continuous

namespace SimpleProduct

variable {ι κ : Type*} {S : ι → Type*} {T : κ → Type*}
  [∀ i, Group (S i)] [∀ j, Group (T j)]
  [∀ i, TopologicalSpace (S i)] [∀ j, TopologicalSpace (T j)]
  [∀ i, IsTopologicalGroup (S i)] [∀ j, IsTopologicalGroup (T j)]
  [∀ i, CompactSpace (S i)] [∀ j, CompactSpace (T j)]
  [∀ i, T2Space (S i)] [∀ j, T2Space (T j)]
  [∀ i, IsSimpleGroup (S i)] [∀ j, IsSimpleGroup (T j)]

/-- Match one chosen simple factor and cancel it on both sides. -/
theorem exists_matching_factor (e : (∀ i, S i) ≃ₜ* ∀ j, T j) (i : ι) :
    ∃ j : κ, Nonempty (S i ≃* T j) ∧
      Nonempty ((∀ k : ↥(({i} : Set ι)ᶜ), S k.val) ≃ₜ* ∀ l : ↥(({j} : Set κ)ᶜ), T l.val) := by
  let K := supported S {i}
  let L := K.map e.toMonoidHom
  have : L.Normal := Subgroup.Normal.map (show K.Normal from inferInstance) _ e.surjective
  let a : L ≃* S i := (e.toMulEquiv.subgroupMap K).symm.trans (axisEquiv S i)
  have : IsSimpleGroup L := a.isSimpleGroup
  have hK : IsClosed (K : Set (∀ i, S i)) := isClosed_supported S {i}
  have hL : IsClosed (L : Set (∀ j, T j)) :=
    e.toHomeomorph.isClosedMap _ hK
  obtain ⟨j, hj⟩ := active_nonempty (K := L)
  let b : L ≃* T j := MulEquiv.ofBijective _ (bijective_eval_of_simple hj)
  have hK' : ProjectsBijectively K {i} := bijective_project_supported S {i}
  let q := quotientCongr e (show K.map e.toMonoidHom = L from rfl)
  exact ⟨j, ⟨a.symm.trans b⟩, ⟨(hK'.quotientEquiv hK).symm.trans
    (q.trans ((projectsBijectively_singleton hj).quotientEquiv hL))⟩⟩

end SimpleProduct

end ProCGroups.NormalSubgroups
