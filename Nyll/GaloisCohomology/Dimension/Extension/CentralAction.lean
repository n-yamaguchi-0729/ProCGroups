/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.Dimension.Extension.CentralConnectingNaturality
public import Nyll.GaloisCohomology.Dimension.Extension.RestrictedSequence

/-!
# Ambient action on the cohomology of a central subgroup

For a central subgroup the ambient elements act by coefficient
endomorphisms. This action commutes with dimension shifting along
the restricted coinduced sequence, as used in Ribes–Zalesskii,
Theorem 7.4.2(b)(ii).
-/

@[expose] public section

noncomputable section
universe u
open CategoryTheory TopRep

namespace ContinuousCohomology

attribute [local instance] TopRep.integralModuleOfRepresentation

variable {G : Type u} [Group G]
    (K : Subgroup G) (hc : K ≤ Subgroup.center G) (A : TopRep.{u} ℤ G)

/-- Acting by an ambient group element is equivariant for a central subgroup. -/
def centralAction (g : G) : res K.subtype A ⟶ res K.subtype A :=
  TopRep.ofHom {
    toContinuousLinearMap := A.ρ g
    isIntertwining' := by
      intro k
      change A.ρ g * A.ρ k.val = A.ρ k.val * A.ρ g
      rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp (hc k.property) g] }

/-- Evaluation recovers the original action. -/
theorem centralAction_apply (g : G) (a : A) : centralAction K hc A g a = A.ρ g a := rfl

/-- The ambient action on restrictions is natural in the coefficients. -/
theorem centralAction_natural {B : TopRep.{u} ℤ G} (g : G) (f : A ⟶ B) :
    centralAction K hc A g ≫ (resFunctor K.subtype).map f =
      (resFunctor K.subtype).map f ≫ centralAction K hc B g := by
  apply ConcreteCategory.hom_ext
  intro a
  exact TopRep.hom_comm_apply f g a

variable [TopologicalSpace G] [IsTopologicalGroup G]

/-- Every ambient element fixes each class of the indicated degree
in the continuous cohomology of the central subgroup. -/
def CentralActionTrivial (n : ℕ) : Prop :=
  ∀ g : G, ∀ x : continuousCohomology n (res K.subtype A),
    map (ContinuousMonoidHom.id K) (centralAction K hc A g) n x = x

/-- A trivial action on coefficients induces trivial action in all degrees. -/
theorem centralActionTrivial_of_trivial (h : ∀ g : G, ∀ a : A, A.ρ g a = a) (n : ℕ) :
    CentralActionTrivial K hc A n := by
  intro g x
  have he : centralAction K hc A g = 𝟙 (res K.subtype A) := by
    apply ConcreteCategory.hom_ext
    intro a
    exact h g a
  rw [he, map_id]
  rfl

variable [CompactSpace G] [LocallyCompactSpace K] [DiscreteTopology A]

/-- The connecting morphism for the restricted coinduced sequence
intertwines the actions of the ambient group. -/
theorem centralAction_connecting (hA : Continuous (fun t : G × A ↦ A.ρ t.1 t.2))
    (g : G) (i : ℕ)
    (x : continuousCohomology i (res K.subtype (coinducedQuotient ℤ G A))) :
    map (ContinuousMonoidHom.id K) (centralAction K hc A g) (i + 1)
        (discreteCoefficientConnecting (restrictedCoinducedSequence K A)
          (restrictedCoinducedSequence_shortExact K A hA) i x) =
      discreteCoefficientConnecting (restrictedCoinducedSequence K A)
        (restrictedCoinducedSequence_shortExact K A hA) i
        (map (ContinuousMonoidHom.id K) (centralAction K hc (coinducedQuotient ℤ G A) g) i x) := by
  let S := coinducedCoefficientShortComplex G A
  let T := restrictedCoinducedSequence K A
  let φ : T ⟶ T :=
    { τ₁ := centralAction K hc S.X₁ g
      τ₂ := centralAction K hc S.X₂ g
      τ₃ := centralAction K hc S.X₃ g
      comm₁₂ := centralAction_natural K hc S.X₁ g S.f
      comm₂₃ := centralAction_natural K hc S.X₂ g S.g }
  have hT := restrictedCoinducedSequence_shortExact K A hA
  exact discreteCoefficientConnecting_naturality φ hT hT i x

end ContinuousCohomology
