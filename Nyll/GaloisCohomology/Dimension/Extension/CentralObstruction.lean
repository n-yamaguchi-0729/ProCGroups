/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.Dimension.Extension.FirstCohomology
public import Nyll.GaloisCohomology.Dimension.Extension.CentralAction

/-!
# Central kernels and the quotient action on obstruction classes

Naturality in degree zero and compatibility of the connecting map with
the ambient action transport triviality of the action to the obstruction module.
-/

@[expose] public section

noncomputable section
universe u
open CategoryTheory TopRep AddCommGroup

namespace ContinuousCohomology

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

private theorem zeroIso_inv_map (B : TopRep.{u} ℤ G) (f : B ⟶ B) (x : B.invariants) :
    (zeroIso B).inv ((invariantsFunctor ℤ G).map f x) =
      map (ContinuousMonoidHom.id G) f 0 ((zeroIso B).inv x) := by
  have he : (invariantsFunctor ℤ G).map f ≫ (zeroIso B).inv =
      (zeroIso B).inv ≫ map (ContinuousMonoidHom.id G) f 0 := by
    rw [Iso.comp_inv_eq, Category.assoc, zeroIso_hom_naturality, Iso.inv_hom_id_assoc]
  exact ConcreteCategory.congr_hom he x

variable [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
variable (K : Subgroup G) [K.Normal] (hK : IsClosed (K : Set G))
  (A : TopRep.{u} ℤ G) [DiscreteTopology A]
  (hA : Continuous (fun t : G × A ↦ A.ρ t.1 t.2))

include hK hA

/-- When the action on the kernel cohomology is trivial, the discrete quotient
representing that cohomology is a trivial module over the quotient group. -/
theorem firstQuotient_trivial (hc : K ≤ Subgroup.center G) (ht : CentralActionTrivial K hc A 1)
    (g : G ⧸ K) (x : firstQuotient K A) : (firstQuotient K A).ρ g x = x := by
  have : CompactSpace K := hK.isClosedEmbedding_subtypeVal.compactSpace
  obtain ⟨e, he⟩ := exists_firstQuotient_equiv K hK A hA
  obtain ⟨a, rfl⟩ := firstProjection_surjective K A x
  rw [← hom_comm_apply]
  apply e.injective
  rw [he, he]
  induction g using QuotientGroup.induction_on with
  | _ g =>
    let Y := coinducedQuotient ℤ G A
    let B := res K.subtype Y
    let S := restrictedCoinducedSequence K A
    let δ := discreteCoefficientConnecting S (restrictedCoinducedSequence_shortExact K A hA) 0
    let f := centralAction K hc Y g
    have hn := zeroIso_inv_map B f a
    exact (congrArg δ hn).trans
      ((centralAction_connecting K hc A hA g 0 ((zeroIso B).inv a)).symm.trans (ht g _))

end ContinuousCohomology
