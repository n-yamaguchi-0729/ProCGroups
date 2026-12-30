/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.NormalSubgroups.SimpleQuotients.IndependentExtension

/-!
# Products of distinct nonabelian simple quotients

Distinct simple kernels are pairwise comaximal. For a nonabelian
simple quotient, this condition is preserved by arbitrary intersections
of closed normal subgroups, so the whole family is independent.
-/

@[expose] public section

namespace ProCGroups.NormalSubgroups

variable {G : Type*} [Group G]

/-- Distinct kernels of simple quotients generate the whole group. -/
theorem sup_eq_top_of_distinct_simple_quotients {K L : Subgroup G} [K.Normal] [L.Normal]
    [IsSimpleGroup (G ⧸ K)] [IsSimpleGroup (G ⧸ L)] (hne : K ≠ L) : K ⊔ L = ⊤ := by
  rcases normal_subgroup_eq_kernel_or_top_of_simple_quotient K (K ⊔ L)
    inferInstance le_sup_left with hK | hK
  · rcases normal_subgroup_eq_kernel_or_top_of_simple_quotient L (K ⊔ L)
      inferInstance le_sup_right with hL | hL
    · exact False.elim (hne (hK.symm.trans hL))
    · exact hL
  · exact hK

/-- Noncommutativity descends along an isomorphism. -/
theorem noncommutative_of_equiv {H : Type*} [Group H] (e : G ≃* H)
    (h : IsNoncommutativeGroup H) : IsNoncommutativeGroup G := by
  intro he
  have hm := map_commutator_eq e.toMonoidHom
  rw [he, Subgroup.map_bot, MonoidHom.range_eq_top.mpr e.surjective] at hm
  exact h hm.symm

variable {ι : Type*} [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {S : ι → Type*} [∀ i, Group (S i)] [∀ i, TopologicalSpace (S i)]
  [∀ i, IsSimpleGroup (S i)] [∀ i, T1Space (S i)] {f : ∀ i, G →ₜ* S i}

/-- **Ribes–Zalesskii, Lemma 8.2.3.** Surjectivity to the full product of
nonabelian simple quotients follows from distinctness of the kernels. -/
theorem surjective_jointHom_of_noncommutative (hf : ∀ i, Function.Surjective (f i))
    (hn : ∀ i, IsNoncommutativeGroup (S i))
    (hinj : Function.Injective fun i ↦ (f i).toMonoidHom.ker) :
    Function.Surjective (jointHom f) := by
  let K := fun i ↦ (f i).toMonoidHom.ker
  let e (i : ι) : (G ⧸ K i) ≃* S i :=
    QuotientGroup.quotientKerEquivOfSurjective (f i).toMonoidHom (hf i)
  have : ∀ i, IsSimpleGroup (G ⧸ K i) := fun i ↦ (e i).isSimpleGroup
  refine surjective_jointHom_of_irredundant hf fun i ↦ ?_
  let T := K '' {j | j ≠ i}
  have hT : sInf T ⊔ K i = ⊤ := by
    apply maximal_open_normal_intersections_nonabelian_simple (K i)
      (noncommutative_of_equiv (e i) (hn i)) (ContinuousMonoidHom.isClosed_ker _)
    · rintro _ ⟨j, _, rfl⟩
      infer_instance
    · rintro _ ⟨j, _, rfl⟩
      exact ContinuousMonoidHom.isClosed_ker _
    · rintro _ ⟨j, hj, rfl⟩
      exact sup_eq_top_of_distinct_simple_quotients (fun h ↦ hj (hinj h))
  have hle : ¬ sInf T ≤ K i := by
    intro h
    rw [sup_of_le_right h] at hT
    obtain ⟨y, hy⟩ := exists_ne (1 : S i)
    obtain ⟨x, rfl⟩ := hf i y
    exact hy (show x ∈ K i by rw [hT]; exact Subgroup.mem_top _)
  obtain ⟨x, hx, hne⟩ := not_le_iff_exists_mem_notMem.mp hle
  exact ⟨x, hne, fun j hj ↦ Subgroup.mem_sInf.mp hx (K j) ⟨j, hj, rfl⟩⟩

end ProCGroups.NormalSubgroups
