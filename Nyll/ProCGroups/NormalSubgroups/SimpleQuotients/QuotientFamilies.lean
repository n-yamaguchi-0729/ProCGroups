/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.NormalSubgroups.SimpleQuotients.NonabelianFamilies

/-!
# Canonical product isomorphisms for simple quotients

Here the maps are the quotient projections themselves. The isomorphisms
are continuous in both directions and agree with those projections on
all representatives.
-/

@[expose] public section

namespace ProCGroups.NormalSubgroups

variable {ι G : Type*} [Group G] [TopologicalSpace G]
  (N : ι → Subgroup G) [∀ i, (N i).Normal]

/-- Projection to the product of a family of quotient groups. -/
def jointQuotient : G →ₜ* ∀ i, G ⧸ N i :=
  jointHom fun i ↦ ContinuousMonoidHom.quotientMk (N i)

/-- Its kernel is the intersection of the subgroups. -/
theorem ker_jointQuotient : (jointQuotient N).toMonoidHom.ker = ⨅ i, N i := by
  ext x
  rw [jointQuotient, mem_ker_jointHom, Subgroup.mem_iInf]
  exact forall_congr' fun _ ↦ QuotientGroup.eq_one_iff x

variable [IsTopologicalGroup G] [CompactSpace G]
  [∀ i, IsClosed (N i : Set G)] [∀ i, IsSimpleGroup (G ⧸ N i)]

/-- **Ribes–Zalesskii, Lemma 8.2.2.** A subfamily giving an epimorphism
extends to a subfamily giving a product description of the quotient by
the full intersection. -/
theorem exists_quotient_product_extension {t : Set ι}
    (ht : Function.Surjective (jointQuotient fun i : t ↦ N i.val)) :
    ∃ u : Set ι, t ⊆ u ∧ ∃ e : (G ⧸ ⨅ i, N i) ≃ₜ* ∀ i : u, G ⧸ N i.val,
      ∀ (x : G) (i : u), e (QuotientGroup.mk' _ x) i = QuotientGroup.mk' (N i.val) x := by
  let f := fun i ↦ ContinuousMonoidHom.quotientMk (N i)
  have hf : ∀ i, Function.Surjective (f i) := fun i ↦ QuotientGroup.mk'_surjective (N i)
  obtain ⟨u, hu, hs, hk⟩ := exists_independent_extension hf
    ((independentQuotients_iff (f := f) (t := t)).mpr ht)
  have hker := hk.trans (ker_jointQuotient N)
  refine ⟨u, hu, ContinuousMonoidHom.quotientContinuousMulEquivOfSurjective _ hs hker, ?_⟩
  intro x i
  rw [ContinuousMonoidHom.quotientContinuousMulEquivOfSurjective_mk]
  rfl

variable (hn : ∀ i, IsNoncommutativeGroup (G ⧸ N i)) (hi : Function.Injective N)

include hn hi in
/-- The joint map is surjective for distinct nonabelian simple quotients. -/
theorem surjective_jointQuotient : Function.Surjective (jointQuotient N) := by
  refine surjective_jointHom_of_noncommutative
    (fun i ↦ QuotientGroup.mk'_surjective (N i)) hn ?_
  intro i j he
  change (QuotientGroup.mk' (N i)).ker = (QuotientGroup.mk' (N j)).ker at he
  rw [QuotientGroup.ker_mk', QuotientGroup.ker_mk'] at he
  exact hi he

/-- **Ribes–Zalesskii, Lemma 8.2.3.** With distinct nonabelian simple
quotients the whole product occurs. -/
noncomputable def noncommutativeQuotientEquiv : (G ⧸ ⨅ i, N i) ≃ₜ* ∀ i, G ⧸ N i :=
  ContinuousMonoidHom.quotientContinuousMulEquivOfSurjective
    (jointQuotient N) (surjective_jointQuotient N hn hi) (ker_jointQuotient N)

/-- Evaluation of the canonical isomorphism on a representative. -/
theorem noncommutativeQuotientEquiv_mk (x : G) (i : ι) :
    noncommutativeQuotientEquiv N hn hi (QuotientGroup.mk' _ x) i =
      QuotientGroup.mk' (N i) x := by
  unfold noncommutativeQuotientEquiv
  rw [ContinuousMonoidHom.quotientContinuousMulEquivOfSurjective_mk]
  rfl

end ProCGroups.NormalSubgroups
