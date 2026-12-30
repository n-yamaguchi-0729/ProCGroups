/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.PrimaryBoundaryRelations
public import Nyll.ProCGroups.Abelian.PrimaryDetection
public import Nyll.ProCGroups.ProC.Subgroups.Closed
public import Nyll.ProCGroups.FiniteGroups.PGroupFormation

/-! # Primary detection of the kernel of an abelian homomorphism -/

@[expose] public section

noncomputable section

open ProCGroups ProCGroups.ProC

namespace ProCGroups.Abelian

variable {A B : Type*} [CommGroup A] [CommGroup B] [TopologicalSpace A] [TopologicalSpace B]
  [IsTopologicalGroup A] [IsTopologicalGroup B] [CompactSpace A] [CompactSpace B]
  [T2Space A] [T2Space B] [TotallyDisconnectedSpace A] [TotallyDisconnectedSpace B]
  (f : A →ₜ* B)

omit [CompactSpace A] [T2Space A] [TotallyDisconnectedSpace A] in
private theorem primaryProjection_eq_one_of_ker
    (q : ℕ) [Fact q.Prime] (h : Function.Injective (primaryQuotientMap q f))
    (a : A) (ha : f a = 1) :
    QuotientGroup.mk' (proCResidualCore (FiniteGroupClass.pGroup q) A) a = 1 := by
  apply h
  rw [primaryQuotientMap_apply_mk, ha, map_one, map_one]

/-- Injectivity on all the original primary quotients detects injectivity. -/
theorem injective_of_primaryQuotientMap_injective
    (h : ∀ q [Fact q.Prime], Function.Injective (primaryQuotientMap q f)) :
    Function.Injective f := by
  apply (injective_iff_map_eq_one f).mpr
  intro a ha
  exact eq_one_of_forall_primaryQuotient a
    (fun q _ => primaryProjection_eq_one_of_ker f q (h q) a ha)

/-- If specialization is injective on every prime-to-p abelian quotient,
its actual kernel is pro-p. -/
theorem proP_ker_of_primaryQuotientMap_injective
    (p : ℕ) [Fact p.Prime]
    (h : ∀ q [Fact q.Prime], q ≠ p → Function.Injective (primaryQuotientMap q f)) :
    HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) f.toMonoidHom.ker := by
  let K := f.toMonoidHom.ker
  have hK : IsClosed (K : Set A) := ContinuousMonoidHom.isClosed_ker f
  let : CompactSpace K := hK.isClosedEmbedding_subtypeVal.compactSpace
  let N := proCResidualCore (FiniteGroupClass.pGroup p) A
  have hN : IsClosed (N : Set A) := proCResidualCore_isClosed (FiniteGroupClass.pGroup p) A
  let : IsClosed (N : Set A) := hN
  let : T2Space (A ⧸ N) := QuotientGroup.instT2Space (H := N)
  let π : K →ₜ* A ⧸ N :=
    (ContinuousMonoidHom.quotientMk N).comp ⟨K.subtype, continuous_subtypeVal⟩
  have hinj : Function.Injective π := by
    apply (injective_iff_map_eq_one π).mpr
    intro a ha
    apply Subtype.ext
    apply eq_one_of_forall_primaryQuotient a.val
    intro q _
    by_cases hqp : q = p
    · subst q
      exact ha
    · exact primaryProjection_eq_one_of_ker f q (h q hqp) a.val a.property
  have hQ : HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) (A ⧸ N) :=
    proCResidualCoreQuotient_hasOpenNormalBasisInClass (FiniteGroupClass.pGroup_formation p)
  have hR := HasOpenNormalBasisInClass.of_isClosed_subgroup_of_fullFormation
    (FiniteGroupClass.pGroup_fullFormation p) hQ π.toMonoidHom.range
    (ContinuousMonoidHom.isClosed_range π)
  let e : K ≃ₜ* π.toMonoidHom.range := ContinuousMulEquiv.ofBijectiveCompactToT2
    π.rangeRestrict.toMonoidHom π.rangeRestrict.continuous
    ⟨fun _ _ hxy => hinj (congrArg Subtype.val hxy), π.toMonoidHom.rangeRestrict_surjective⟩
  exact HasOpenNormalBasisInClass.ofContinuousMulEquiv hR e.symm

end ProCGroups.Abelian
