/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Topology.Algebra.Group.Subgroup
public import Mathlib.Topology.Algebra.Group.Compact
public import Mathlib.Topology.Separation.Hausdorff

/-! # Reciprocity with a discrete degree coordinate -/

public section

open Topology

namespace ProCGroups.Abelian

variable {A B C D : Type*} [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
    [AddCommGroup B] [TopologicalSpace B] [T2Space B]

/-- All fibres of a homomorphism with compact kernel are compact,
including those outside its image. -/
theorem isCompact_degree_fiber (d : A →+ ℤ) (hc : IsCompact (d.ker : Set A)) (n : ℤ) :
    IsCompact (d ⁻¹' {n}) := by
  by_cases h : ∃ a, d a = n
  · obtain ⟨a, rfl⟩ := h
    have he : d ⁻¹' {d a} = (fun x ↦ x + a) '' (d.ker : Set A) := by
      ext x
      constructor
      · intro hx
        refine ⟨x - a, ?_, sub_add_cancel _ _⟩
        change d (x - a) = 0
        rw [map_sub, sub_eq_zero]
        exact hx
      · rintro ⟨b, hb, rfl⟩
        change d (b + a) = d a
        rw [map_add, AddMonoidHom.mem_ker.mp hb, zero_add]
    rw [he]
    exact hc.image (continuous_id.add_const _)
  · rw [show d ⁻¹' {n} = ∅ from Set.eq_empty_of_forall_notMem fun a ha ↦ h ⟨a, ha⟩]
    exact isCompact_empty

/-- The two coordinates together recover the topology, even when the
first coordinate alone has dense nonclosed image. -/
theorem isClosedEmbedding_with_degree (f : A →+ B) (hf : Continuous f)
    (hi : Function.Injective f) (d : A →+ ℤ) (hd : Continuous d)
    (hc : IsCompact (d.ker : Set A)) : IsClosedEmbedding (f.prod d) := by
  apply IsClosedEmbedding.of_continuous_injective_isClosedMap (hf.prodMk hd)
    (fun _ _ h ↦ hi (congrArg Prod.fst h))
  intro S hS
  apply isOpen_compl_iff.mp
  apply isOpen_iff_forall_mem_open.mpr
  rintro ⟨b, n⟩ hb
  let K := (d ⁻¹' {n}) ∩ S
  have hk : IsCompact K := (isCompact_degree_fiber d hc n).inter_right hS
  refine ⟨(f '' K)ᶜ ×ˢ {n}, ?_, (hk.image hf).isClosed.isOpen_compl.prod (isOpen_discrete _),
    ?_, rfl⟩
  · rintro _ ⟨ht, hu⟩ ⟨a, ha, rfl⟩
    exact ht ⟨a, ⟨hu, ha⟩, rfl⟩
  · rintro ⟨a, ⟨ha, hs⟩, e⟩
    exact hb ⟨a, hs, Prod.ext e ha⟩

omit [IsTopologicalAddGroup A] [T2Space B] in
/-- A continuous homomorphism mapping a dense system of elements into
a closed embedded subgroup lifts uniquely, preserving those elements. -/
theorem existsUnique_lift_of_dense [AddCommGroup C] [TopologicalSpace C]
    [AddCommGroup D] (u : D →+ A) (hu : DenseRange u) (v : D →+ C)
    (p : C →+ B) (hp : IsClosedEmbedding p) (f : A →+ B) (hf : Continuous f)
    (he : ∀ x, f (u x) = p (v x)) :
    ∃! g : A →+ C, Continuous g ∧ (∀ x, g (u x) = v x) ∧ ∀ a, p (g a) = f a := by
  have hr (a : A) : ∃ c, p c = f a :=
    hu.induction_on a (hp.isClosed_range.preimage hf) fun x ↦ ⟨v x, (he x).symm⟩
  choose g hg using hr
  let φ : A →+ C :=
    { toFun := g
      map_zero' := hp.injective (by rw [hg, map_zero, map_zero])
      map_add' := fun x y ↦ hp.injective (by rw [hg, map_add, map_add, hg, hg]) }
  refine ⟨φ, ⟨?_, fun x ↦ hp.injective ((hg _).trans (he x)), hg⟩, ?_⟩
  · apply hp.isEmbedding.continuous_iff.mpr
    rwa [show p ∘ φ = f from funext hg]
  · rintro ψ ⟨-, -, hψ⟩
    exact AddMonoidHom.ext fun a ↦ hp.injective ((hψ a).trans (hg a).symm)

end ProCGroups.Abelian
