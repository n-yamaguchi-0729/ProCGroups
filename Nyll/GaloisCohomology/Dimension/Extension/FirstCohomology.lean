/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.Dimension.Extension.FirstQuotient
public import Nyll.GaloisCohomology.Dimension.Extension.Obstruction

/-!
# Identifying the obstruction module with first continuous cohomology

The projection and the connecting map are surjective and have the same
kernel, by exactness at the invariant vectors.
-/

@[expose] public section

noncomputable section
universe u
open CategoryTheory TopRep AddCommGroup

namespace ContinuousCohomology

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

private theorem exists_equiv_of_same_kernel {V W T : Type*}
    [AddCommGroup V] [AddCommGroup W] [AddCommGroup T]
    (q : V →+ W) (d : V →+ T) (hq : Function.Surjective q) (hd : Function.Surjective d)
    (hk : ∀ x, q x = 0 ↔ d x = 0) : ∃ e : W ≃+ T, ∀ x, e (q x) = d x := by
  let b : {f : V →+ T // q.ker ≤ f.ker} := ⟨d, fun x hx ↦ (hk x).mp hx⟩
  let f := q.liftOfSurjective hq b
  have hf (x : V) : f (q x) = d x :=
    q.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv hq) b x
  have hi : Function.Injective f := by
    apply (injective_iff_map_eq_zero _).mpr
    intro y
    obtain ⟨x, rfl⟩ := hq y
    rw [hf]
    exact (hk x).mpr
  have hs : Function.Surjective f := by
    intro z
    obtain ⟨x, rfl⟩ := hd z
    exact ⟨q x, hf x⟩
  exact ⟨AddEquiv.ofBijective f ⟨hi, hs⟩, hf⟩

variable [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
variable (K : Subgroup G) [K.Normal] [CompactSpace K] (hK : IsClosed (K : Set G))
  (A : TopRep.{u} ℤ G) [DiscreteTopology A]
  (hA : Continuous (fun t : G × A ↦ A.ρ t.1 t.2))

include hK

/-- The quotient by the liftable fixed vectors realizes first cohomology of K. -/
theorem exists_firstQuotient_equiv :
    ∃ e : firstQuotient K A ≃+ continuousCohomology 1 (res K.subtype A),
      ∀ x : quotientInvariants (coinducedQuotient ℤ G A) K, e (firstProjection K A x) =
        fixedConnecting (restrictedCoinducedSequence K A)
          (restrictedCoinducedSequence_shortExact K A hA) x := by
  let S := restrictedCoinducedSequence K A
  have hS := restrictedCoinducedSequence_shortExact K A hA
  let q : quotientInvariants (coinducedQuotient ℤ G A) K →+ firstQuotient K A :=
    { toFun := firstProjection K A
      map_zero' := map_zero (firstProjection K A).hom
      map_add' := map_add (firstProjection K A).hom }
  have hs : Function.Surjective (fixedConnecting S hS) :=
    (surjective_connecting_of_vanishing S hS 0 (res_coinduced_eq_zero K hK A 0)).comp
      (ConcreteCategory.bijective_of_isIso (zeroIso S.X₃).inv).surjective
  apply exists_equiv_of_same_kernel q (fixedConnecting S hS) (firstProjection_surjective K A) hs
  exact fun x ↦ (firstProjection_eq_zero_iff K A x).trans (fixedConnecting_eq_zero_iff S hS x).symm

end ContinuousCohomology
