/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.TopologicalAbelianization
public import Nyll.ProCGroups.Abelian.TopologicalAbelianizationKernel
public import Nyll.ProCGroups.FiniteGroups.StandardClasses
public import Nyll.ProCGroups.ProC.MaximalQuotients.ResidualPrimeExclusion
public import Nyll.ProCGroups.Topologies.ContinuousMonoidHom
public import Nyll.ProCGroups.Topologies.QuotientMaps
public import Nyll.ProCGroups.Topologies.TopologicallyCharacteristicSubgroups
public import Mathlib.Algebra.Group.IsCommutative
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Topology.Separation.Hausdorff

/-!
# Descent of finite abelian-by-abelian quotients

Let a continuous epimorphism have pro-p kernels on the abelianizations of the preimages of
open subgroups defining finite abelian quotients. A finite quotient whose commutator is an
abelian Sigma-group, with p outside Sigma, descends through this epimorphism exactly when
its abelianization descends.

The proof constructs the open subgroup as the kernel of the descended abelian quotient. Its
preimage maps to the actual commutator subgroup of the finite target. The pro-p kernel is
killed by this abelian Sigma-group, so the original kernel is killed by the original finite
quotient map.

Surjectivity of the finite-target map and nonemptiness of Sigma are not needed.
-/

@[expose] public section

noncomputable section

open scoped IsMulCommutative

namespace ProCGroups.Abelian

universe u v w

/-- A continuous map descends uniquely along a compact-to-Hausdorff
surjection when it kills its kernel. -/
theorem existsUnique_continuous_factor_of_ker_le
    {G : Type u} [Group G] [TopologicalSpace G] [CompactSpace G]
    {Q : Type v} [Group Q] [TopologicalSpace Q] [T2Space Q]
    {A : Type w} [Group A] [TopologicalSpace A]
    (f : G →ₜ* Q) (hf : Function.Surjective f) (q : G →ₜ* A)
    (hker : f.toMonoidHom.ker ≤ q.toMonoidHom.ker) :
    ∃! r : Q →ₜ* A, r.comp f = q := by
  let rAlg : Q →* A :=
    f.toMonoidHom.liftOfSurjective hf ⟨q.toMonoidHom, hker⟩
  have hrAlg : rAlg.comp f.toMonoidHom = q.toMonoidHom := by
    apply MonoidHom.ext
    intro x
    exact MonoidHom.liftOfRightInverse_comp_apply
      (f := f.toMonoidHom) (f_inv := Function.surjInv hf)
      (Function.rightInverse_surjInv hf) ⟨q.toMonoidHom, hker⟩ x
  have hrcont : Continuous rAlg := by
    apply (Topology.IsQuotientMap.of_surjective_continuous
      hf f.continuous_toFun).continuous_iff.mpr
    convert q.continuous_toFun using 1
    funext x
    exact DFunLike.congr_fun hrAlg x
  let r : Q →ₜ* A := ⟨rAlg, hrcont⟩
  have hr : r.comp f = q := by
    apply _root_.ContinuousMonoidHom.ext
    intro x
    exact DFunLike.congr_fun hrAlg x
  refine ⟨r, hr, ?_⟩
  intro r' hr'
  apply _root_.ContinuousMonoidHom.ext
  intro y
  obtain ⟨x, rfl⟩ := hf y
  exact (DFunLike.congr_fun hr' x).trans (DFunLike.congr_fun hr x).symm

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G]
variable {Q : Type v} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
  [T2Space Q]
variable {A : Type w} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
  [Finite A] [T2Space A]

/-- A finite abelian-by-abelian Sigma quotient kills the original kernel
exactly when its abelianization kills the abelianized kernel, provided
the abelianized kernels over open subgroups with abelian quotient are
pro-p and p is excluded. -/
theorem ker_le_ker_iff_abelian_kernel_of_proP_open_kernels
    (p : ℕ) [Fact p.Prime] {sigma : Set ℕ} (hp : p ∉ sigma)
    (f : G →ₜ* Q) (hf : Function.Surjective f)
    (hopen : ∀ H : OpenSubgroup Q,
      Subgroup.closedCommutator Q ≤ (H : Subgroup Q) →
      ProC.HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p)
        (TopologicalAbelianization.map
          (ContinuousMonoidHom.restrictPreimage f (H : Subgroup Q))).toMonoidHom.ker)
    [IsMulCommutative (commutator A)]
    (hA : FiniteGroupClass.sigmaGroup sigma (commutator A))
    (q : G →ₜ* A) :
    f.toMonoidHom.ker ≤ q.toMonoidHom.ker ↔
      (TopologicalAbelianization.map f).toMonoidHom.ker ≤
        (TopologicalAbelianization.map q).toMonoidHom.ker := by
  constructor
  · intro hker
    rw [TopologicalAbelianization.ker_map_of_surjective f hf]
    rintro a ⟨g, hg, rfl⟩
    change TopologicalAbelianization.mk A (q g) = 1
    rw [show q g = 1 from hker hg, map_one]
  · intro hab
    let qa : G →ₜ* TopologicalAbelianization A :=
      (TopologicalAbelianization.mkₜ A).comp q
    have hqa : f.toMonoidHom.ker ≤ qa.toMonoidHom.ker := by
      intro g hg
      have hga : TopologicalAbelianization.mk G g ∈
          (TopologicalAbelianization.map f).toMonoidHom.ker := by
        change TopologicalAbelianization.mk Q (f g) = 1
        rw [show f g = 1 from hg, map_one]
      exact hab hga
    obtain ⟨r, hr, -⟩ := existsUnique_continuous_factor_of_ker_le f hf qa hqa
    let H : OpenSubgroup Q :=
      { toSubgroup := r.toMonoidHom.ker
        isOpen' := (isOpen_discrete ({1} : Set (TopologicalAbelianization A))).preimage
          r.continuous_toFun }
    have hH : Subgroup.closedCommutator Q ≤ (H : Subgroup Q) := by
      intro x hx
      change r x = 1
      calc
        _ = TopologicalAbelianization.lift r (TopologicalAbelianization.mk Q x) :=
          (TopologicalAbelianization.lift_apply_mk r x).symm
        _ = 1 := by rw [TopologicalAbelianization.mk_eq_one_iff.mpr hx, map_one]
    let T : Subgroup G := (H : Subgroup Q).comap f.toMonoidHom
    let fH : T →ₜ* (H : Subgroup Q) :=
      ContinuousMonoidHom.restrictPreimage f (H : Subgroup Q)
    have hqT (x : T) : q x.val ∈ commutator A := by
      have hx : r (f x.val) = 1 := x.property
      have hpoint : r (f x.val) = TopologicalAbelianization.mk A (q x.val) :=
        DFunLike.congr_fun hr x.val
      have hmem : q x.val ∈ Subgroup.closedCommutator A :=
        TopologicalAbelianization.mk_eq_one_iff.mp (hpoint.symm.trans hx)
      rw [Subgroup.closedCommutator_eq_commutator_of_discrete] at hmem
      exact hmem
    let qH : T →ₜ* commutator A :=
      { toMonoidHom :=
          { toFun := fun x => ⟨q x.val, hqT x⟩
            map_one' := Subtype.ext q.map_one
            map_mul' := fun x y => Subtype.ext (q.map_mul x.val y.val) }
        continuous_toFun :=
          (q.continuous_toFun.comp continuous_subtype_val).subtype_mk hqT }
    let b : TopologicalAbelianization T →ₜ* commutator A :=
      TopologicalAbelianization.lift qH
    let K : Subgroup (TopologicalAbelianization T) :=
      (TopologicalAbelianization.map fH).toMonoidHom.ker
    let kmap : K →ₜ* commutator A :=
      b.comp (ContinuousMonoidHom.subtype K)
    have hkill (x : K) : kmap x = 1 :=
      ProC.continuousMonoidHom_eq_one_of_proP_to_finite_sigmaGroup
        p hp (hopen H hH) hA kmap x
    intro g hg
    let t : T := ⟨g, by
      change f g ∈ H
      rw [show f g = 1 from hg]
      exact H.one_mem⟩
    have hft : fH t = 1 :=
      ContinuousMonoidHom.restrictPreimage_eq_one_iff.mpr hg
    have ht : TopologicalAbelianization.mk T t ∈ K := by
      change TopologicalAbelianization.mk (H : Subgroup Q) (fH t) = 1
      rw [hft, map_one]
    have hvalue := hkill ⟨TopologicalAbelianization.mk T t, ht⟩
    change TopologicalAbelianization.lift qH (TopologicalAbelianization.mk T t) = 1
      at hvalue
    rw [TopologicalAbelianization.lift_apply_mk] at hvalue
    exact congrArg (fun x : commutator A => (x : A)) hvalue

/-- The abelianized kernel criterion constructs the unique continuous
factorization of the original finite-target map through the epimorphism. -/
theorem existsUnique_factor_iff_abelian_kernel_of_proP_open_kernels
    (p : ℕ) [Fact p.Prime] {sigma : Set ℕ} (hp : p ∉ sigma)
    (f : G →ₜ* Q) (hf : Function.Surjective f)
    (hopen : ∀ H : OpenSubgroup Q,
      Subgroup.closedCommutator Q ≤ (H : Subgroup Q) →
      ProC.HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p)
        (TopologicalAbelianization.map
          (ContinuousMonoidHom.restrictPreimage f (H : Subgroup Q))).toMonoidHom.ker)
    [IsMulCommutative (commutator A)]
    (hA : FiniteGroupClass.sigmaGroup sigma (commutator A))
    (q : G →ₜ* A) :
    (∃! r : Q →ₜ* A, r.comp f = q) ↔
      (TopologicalAbelianization.map f).toMonoidHom.ker ≤
        (TopologicalAbelianization.map q).toMonoidHom.ker := by
  constructor
  · rintro ⟨r, hr, -⟩
    apply (ker_le_ker_iff_abelian_kernel_of_proP_open_kernels p hp f hf hopen hA q).mp
    intro g hg
    have hpoint : r (f g) = q g := DFunLike.congr_fun hr g
    rw [show f g = 1 from hg, map_one] at hpoint
    exact hpoint.symm
  · intro hab
    exact existsUnique_continuous_factor_of_ker_le f hf q
      ((ker_le_ker_iff_abelian_kernel_of_proP_open_kernels p hp f hf hopen hA q).mpr hab)

/-- A finite abelian-by-abelian Sigma map descends if and only if its
induced map on topological abelianizations descends. All factor maps are
continuous, and the equality concerns the original maps. -/
theorem finite_quotient_descends_iff_abelianization_descends
    (p : ℕ) [Fact p.Prime] {sigma : Set ℕ} (hp : p ∉ sigma)
    (f : G →ₜ* Q) (hf : Function.Surjective f)
    (hopen : ∀ H : OpenSubgroup Q,
      Subgroup.closedCommutator Q ≤ (H : Subgroup Q) →
      ProC.HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p)
        (TopologicalAbelianization.map
          (ContinuousMonoidHom.restrictPreimage f (H : Subgroup Q))).toMonoidHom.ker)
    [IsMulCommutative (commutator A)]
    (hA : FiniteGroupClass.sigmaGroup sigma (commutator A))
    (q : G →ₜ* A) :
    (∃ r : Q →ₜ* A, r.comp f = q) ↔
      ∃ r : TopologicalAbelianization Q →ₜ* TopologicalAbelianization A,
        r.comp (TopologicalAbelianization.map f) = TopologicalAbelianization.map q := by
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨TopologicalAbelianization.map r, ?_⟩
    rw [← TopologicalAbelianization.map_comp, hr]
  · rintro ⟨r, hr⟩
    have hab : (TopologicalAbelianization.map f).toMonoidHom.ker ≤
        (TopologicalAbelianization.map q).toMonoidHom.ker := by
      intro a ha
      have hpoint : r (TopologicalAbelianization.map f a) =
          TopologicalAbelianization.map q a := DFunLike.congr_fun hr a
      rw [show TopologicalAbelianization.map f a = 1 from ha, map_one] at hpoint
      exact hpoint.symm
    obtain ⟨r, hr, -⟩ :=
      (existsUnique_factor_iff_abelian_kernel_of_proP_open_kernels p hp f hf hopen hA q).mpr hab
    exact ⟨r, hr⟩

end ProCGroups.Abelian
