/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Group.TypeTags.Hom
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.DenseEmbedding

/-! # Quotients of dense subgroups by finite-index preimages -/

@[expose] public section

namespace ProCGroups.Abelian

variable {A G : Type*} [AddCommGroup A] [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] (ρ : A →+ Additive G)
    (hd : DenseRange (AddMonoidHom.toMultiplicativeLeft ρ))
    (N : AddSubgroup A) [Finite (A ⧸ N)] (R : Subgroup G) [IsClosed (R : Set G)]

local notation "πρ" => AddMonoidHom.comp (MonoidHom.toAdditive (QuotientGroup.mk' R)) ρ

/-- If the preimage of a closed subgroup under a dense homomorphism has
finite index, the map identifies the two quotients. -/
noncomputable def quotientEquivOfDense (he : N = (πρ).ker) :
    (A ⧸ N) ≃+ Additive (G ⧸ R) := by
  let u := QuotientAddGroup.lift N πρ he.le
  let v (a : A ⧸ N) := (u a).toMul
  have h := (QuotientGroup.mk'_surjective R).denseRange.comp hd QuotientGroup.continuous_mk
  refine QuotientAddGroup.liftEquiv N (φ := πρ) ?_ he
  intro z
  have hz : z.toMul ∈ Set.range v := by
    apply h.induction_on (p := fun x ↦ x ∈ Set.range v) z.toMul
    · exact (Set.finite_range v).isClosed
    · intro a
      exact ⟨QuotientAddGroup.mk' N a.toAdd, rfl⟩
  obtain ⟨c, hc⟩ := hz
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective N c
  exact ⟨a, Additive.toMul.injective hc⟩

@[simp]
theorem quotientEquivOfDense_mk (he : N = (πρ).ker) (a : A) :
    quotientEquivOfDense ρ hd N R he (QuotientAddGroup.mk' N a) =
      Additive.ofMul (QuotientGroup.mk' R (ρ a).toMul) :=
  rfl

end ProCGroups.Abelian
