/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/
module

public import Nyll.ProCGroups.Abelian.PrimaryQuotientSplitting

/-!
# Original diagonal boundary relations survive primary reduction

The proved canonical primary product decomposition supplies a continuous section of the
actual pro-p quotient. That section is natural for all continuous group homomorphisms.
Applying it to every original boundary parameter shows that the original diagonal relation
is still the entire relation after pro-p reduction.
-/

@[expose] public section
noncomputable section

namespace ProCGroups.ProC

universe u v
attribute [local instance] proCResidualCore_isClosed

variable (p : ℕ) [Fact p.Prime]
variable (A : Type u) [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]
    [CompactSpace A] [T2Space A] [TotallyDisconnectedSpace A]

/-- The original primary quotient has its canonical continuous section into the full group. -/
def primaryQuotientSection :
    A ⧸ proCResidualCore (FiniteGroupClass.pGroup p) A →ₜ* A :=
  (ContinuousMonoidHom.ofClass (primaryQuotientPairEquiv p A).symm).comp
    { toMonoidHom := (MonoidHom.id _).prod (1 : _ →* _)
      continuous_toFun := continuous_id.prodMk continuous_const }

/-- The section retains the original primary quotient element exactly. -/
theorem primaryQuotientSection_projection
    (x : A ⧸ proCResidualCore (FiniteGroupClass.pGroup p) A) :
    QuotientGroup.mk' (proCResidualCore (FiniteGroupClass.pGroup p) A)
      (primaryQuotientSection p A x) = x :=
  congrArg Prod.fst ((primaryQuotientPairEquiv p A).apply_symm_apply (x, 1))

/-- Its complementary prime-to-p coordinate is trivial. -/
theorem primaryQuotientSection_complement
    (x : A ⧸ proCResidualCore (FiniteGroupClass.pGroup p) A) :
    QuotientGroup.mk' (proCResidualCore (FiniteGroupClass.sigmaGroup ({p}ᶜ : Set ℕ)) A)
      (primaryQuotientSection p A x) = 1 :=
  congrArg Prod.snd ((primaryQuotientPairEquiv p A).apply_symm_apply (x, 1))

/-- The canonical primary section is injective because the original projection retracts it. -/
theorem primaryQuotientSection_injective : Function.Injective (primaryQuotientSection p A) := by
  intro x y h
  have hh := congrArg (QuotientGroup.mk'
    (proCResidualCore (FiniteGroupClass.pGroup p) A)) h
  exact (primaryQuotientSection_projection p A x).symm.trans
    (hh.trans (primaryQuotientSection_projection p A y))

variable {A}
variable {B : Type v} [CommGroup B] [TopologicalSpace B] [IsTopologicalGroup B]
    [CompactSpace B] [T2Space B] [TotallyDisconnectedSpace B]

omit [CompactSpace A] [T2Space A] [TotallyDisconnectedSpace A] in
private theorem primaryResidual_le_finite_pGroup_kernel
    {H : Type*} [Group H] [TopologicalSpace H] [DiscreteTopology H]
    (hH : FiniteGroupClass.pGroup p H) (f : A →ₜ* H) :
    proCResidualCore (FiniteGroupClass.pGroup p) A ≤ f.toMonoidHom.ker := by
  let : Finite H := hH.1
  let N := f.toMonoidHom.ker
  let e : (A ⧸ N) ≃* f.toMonoidHom.range :=
    QuotientGroup.quotientKerEquivRange f.toMonoidHom
  let : Finite (A ⧸ N) := Finite.of_equiv f.toMonoidHom.range e.symm.toEquiv
  let : DiscreteTopology (A ⧸ N) :=
    QuotientGroup.discreteTopology (OpenNormalSubgroup.ker f).toOpenSubgroup.isOpen
  have hclass : FiniteGroupClass.pGroup p (A ⧸ N) :=
    ⟨inferInstance, (hH.2.to_subgroup f.toMonoidHom.range).of_injective
      e.toMonoidHom e.injective⟩
  exact proCResidualCore_le_of_proCQuotient N (ContinuousMonoidHom.isClosed_ker f)
    (HasOpenNormalBasisInClass.of_finite_discrete
      (FiniteGroupClass.pGroup_formation p).quotientClosed hclass)

omit [CompactSpace A] [T2Space A] [TotallyDisconnectedSpace A] in
/-- Every continuous map to a pro-p group kills the original primary residual core,
also when the target is in a different universe. -/
theorem primaryResidual_le_proP_kernel
    {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    (hH : HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) H) (f : A →ₜ* H) :
    proCResidualCore (FiniteGroupClass.pGroup p) A ≤ f.toMonoidHom.ker := by
  intro a ha
  change f a = 1
  apply hH.eq_one_of_mem_all_openNormalSubgroupInClass
  intro V
  apply (QuotientGroup.eq_one_iff (N := V.val.toSubgroup) (f a)).mp
  exact primaryResidual_le_finite_pGroup_kernel p V.property (V.quotientProj.comp f) ha

omit [CompactSpace A] [T2Space A] [TotallyDisconnectedSpace A] in
/-- The actual homomorphism induced on the original primary quotients. -/
def primaryQuotientMap (f : A →ₜ* B) :
    A ⧸ proCResidualCore (FiniteGroupClass.pGroup p) A →ₜ*
      B ⧸ proCResidualCore (FiniteGroupClass.pGroup p) B :=
  QuotientGroup.liftₜ _
    ((ContinuousMonoidHom.quotientMk (proCResidualCore (FiniteGroupClass.pGroup p) B)).comp f)
    (primaryResidual_le_proP_kernel p
      (proCResidualCoreQuotient_hasOpenNormalBasisInClass (FiniteGroupClass.pGroup_formation p))
      ((ContinuousMonoidHom.quotientMk
        (proCResidualCore (FiniteGroupClass.pGroup p) B)).comp f))

omit [CompactSpace A] [T2Space A] [TotallyDisconnectedSpace A] in
/-- Primary reduction retains the original homomorphism on every representative. -/
theorem primaryQuotientMap_apply_mk (f : A →ₜ* B) (a : A) :
    primaryQuotientMap p f
      (QuotientGroup.mk' (proCResidualCore (FiniteGroupClass.pGroup p) A) a) =
      QuotientGroup.mk' (proCResidualCore (FiniteGroupClass.pGroup p) B) (f a) := rfl

/-- The original primary section commutes with every continuous homomorphism,
not only with automorphisms of one group. -/
theorem primaryQuotientSection_naturality (f : A →ₜ* B)
    (x : A ⧸ proCResidualCore (FiniteGroupClass.pGroup p) A) :
    f (primaryQuotientSection p A x) =
      primaryQuotientSection p B (primaryQuotientMap p f x) := by
  apply (primaryQuotientPairEquiv p B).injective
  apply Prod.ext
  · change QuotientGroup.mk' (proCResidualCore (FiniteGroupClass.pGroup p) B)
        (f (primaryQuotientSection p A x)) = _
    calc
      _ = primaryQuotientMap p f
          (QuotientGroup.mk' (proCResidualCore (FiniteGroupClass.pGroup p) A)
            (primaryQuotientSection p A x)) := rfl
      _ = primaryQuotientMap p f x :=
        congrArg (primaryQuotientMap p f) (primaryQuotientSection_projection p A x)
      _ = _ := (primaryQuotientSection_projection p B (primaryQuotientMap p f x)).symm
  · let q : B →ₜ* B ⧸
        proCResidualCore (FiniteGroupClass.sigmaGroup ({p}ᶜ : Set ℕ)) B :=
      ContinuousMonoidHom.quotientMk _
    have hzero : q (f (primaryQuotientSection p A x)) = 1 :=
      continuousMonoidHom_eq_one_of_proP_to_proSigma p
        (sigma := ({p}ᶜ : Set ℕ)) (fun h => h (Set.mem_singleton p))
        (proCResidualCoreQuotient_hasOpenNormalBasisInClass
          (FiniteGroupClass.pGroup_formation p))
        (proCResidualCoreQuotient_hasOpenNormalBasisInClass
          (FiniteGroupClass.sigmaGroup_fullFormation ({p}ᶜ : Set ℕ)).melnikovFormation.formation)
        (q.comp (f.comp (primaryQuotientSection p A))) x
    exact hzero.trans
      (primaryQuotientSection_complement p B (primaryQuotientMap p f x)).symm

/-- Primary reduction preserves injectivity of the original continuous abelian map. -/
theorem primaryQuotientMap_injective (f : A →ₜ* B) (hf : Function.Injective f) :
    Function.Injective (primaryQuotientMap p f) := by
  intro x y h
  apply primaryQuotientSection_injective p A
  apply hf
  exact (primaryQuotientSection_naturality p f x).trans
    ((congrArg (primaryQuotientSection p B) h).trans
      (primaryQuotientSection_naturality p f y).symm)

/-- If the original finite boundary family has only diagonal relations,
its actual primary quotient family has only diagonal relations as well. -/
theorem primaryQuotient_boundary_relation_is_diagonal
    {ι : Type*} [Fintype ι] (b : ι → A →ₜ* B)
    (hrelations : ∀ a : ι → A, (∏ i, b i (a i)) = 1 → ∀ i j, a i = a j)
    (a : ι → A ⧸ proCResidualCore (FiniteGroupClass.pGroup p) A)
    (ha : (∏ i, primaryQuotientMap p (b i) (a i)) = 1) :
    ∀ i j, a i = a j := by
  have hfull : (∏ i, b i (primaryQuotientSection p A (a i))) = 1 := by
    calc
      _ = ∏ i, primaryQuotientSection p B (primaryQuotientMap p (b i) (a i)) :=
        Finset.prod_congr rfl (fun i _ => primaryQuotientSection_naturality p (b i) (a i))
      _ = primaryQuotientSection p B (∏ i, primaryQuotientMap p (b i) (a i)) :=
        (map_prod (primaryQuotientSection p B) _ _).symm
      _ = 1 := by rw [ha, map_one]
  intro i j
  exact primaryQuotientSection_injective p A
    (hrelations (fun k => primaryQuotientSection p A (a k)) hfull i j)

/-- Every original diagonal boundary relation remains a diagonal relation
in the actual primary quotient family. -/
theorem primaryQuotient_boundary_diagonal_relation
    {ι : Type*} [Fintype ι] (b : ι → A →ₜ* B)
    (hdiagonal : ∀ a : A, (∏ i, b i a) = 1)
    (a : A ⧸ proCResidualCore (FiniteGroupClass.pGroup p) A) :
    (∏ i, primaryQuotientMap p (b i) a) = 1 := by
  apply primaryQuotientSection_injective p B
  rw [map_one, map_prod]
  calc
    (∏ i, primaryQuotientSection p B (primaryQuotientMap p (b i) a)) =
        ∏ i, b i (primaryQuotientSection p A a) :=
      Finset.prod_congr rfl (fun i _ => (primaryQuotientSection_naturality p (b i) a).symm)
    _ = 1 := hdiagonal (primaryQuotientSection p A a)

end ProCGroups.ProC
