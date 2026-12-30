/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Basic
public import Nyll.ProCGroups.FreeProC.Subdirect.LiftingStep
public import Nyll.ProCGroups.LocalWeight.ChiefSteps

/-!
# Classes of profinite epimorphisms

Ribes–Zalesskii, Definition 3.5.1. Membership is tested on a continuous
homomorphism. The ambient profinite hypotheses and surjectivity are
supplied by the embedding problem. This allows even empty subclasses
when imposing conditions on the kernel.
-/

@[expose] public section

namespace ProCGroups.FreeProC.Characterization

open LocalWeight ProC

universe u

/-- A class of maps, evaluated on continuous epimorphisms of profinite groups. -/
structure EpimorphismClass where
  /-- Membership predicate. -/
  Mem : ∀ {A B : Type u} [Group A] [Group B] [TopologicalSpace A] [TopologicalSpace B],
    (A →ₜ* B) → Prop

namespace EpimorphismClass

/-- An admissible class contains a profinite epimorphism and is closed
under both factors formed by dividing its source by a closed normal
subgroup of the kernel. -/
structure Admissible (E : EpimorphismClass.{u}) : Prop where
  /-- There exists a member. -/
  nonempty : ∃ A B : ProfiniteGrp.{u}, ∃ α : A →ₜ* B, Function.Surjective α ∧ E.Mem α
  /-- Both canonical maps in the factorization remain in the class. -/
  factor : ∀ {A : Type u} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [CompactSpace A] [T2Space A] [TotallyDisconnectedSpace A]
    {B : Type u} [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    [CompactSpace B] [T2Space B] [TotallyDisconnectedSpace B]
    (α : A →ₜ* B), Function.Surjective α → E.Mem α →
    ∀ (N : Subgroup A) [N.Normal], IsClosed (N : Set A) → ∀ h : N ≤ α.toMonoidHom.ker,
    E.Mem (ContinuousMonoidHom.quotientMk N) ∧ E.Mem (QuotientGroup.liftₜ N α h)

/-- Restrict to finite kernels. -/
def finiteKernel (E : EpimorphismClass.{u}) : EpimorphismClass.{u} where
  Mem α := E.Mem α ∧ Finite α.toMonoidHom.ker

/-- The subclass with finite minimal normal kernel, denoted by
`E_f` in Ribes–Zalesskii. -/
def chief (E : EpimorphismClass.{u}) : EpimorphismClass.{u} where
  Mem α := E.finiteKernel.Mem α ∧ IsChiefStep α.toMonoidHom.ker ⊥

/-- Restrict to finite abelian minimal normal kernels. -/
def abelianChief (E : EpimorphismClass.{u}) : EpimorphismClass.{u} where
  Mem α := E.chief.Mem α ∧ IsMulCommutative α.toMonoidHom.ker

/-- Epimorphisms between pro-`C` groups. -/
def proC (C : FiniteGroupClass.{u}) : EpimorphismClass.{u} where
  Mem {A B} _ _ _ _ _ := HasOpenNormalBasisInClass C A ∧ HasOpenNormalBasisInClass C B

/-- Restrict the class to maps whose kernels are pro-`D`. -/
def withProKernel (E : EpimorphismClass.{u}) (D : FiniteGroupClass.{u}) :
    EpimorphismClass.{u} where
  Mem α := E.Mem α ∧ HasOpenNormalBasisInClass D α.toMonoidHom.ker

end EpimorphismClass

end ProCGroups.FreeProC.Characterization
