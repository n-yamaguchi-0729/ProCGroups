/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.TopologicalAbelianization
public import Nyll.ProCGroups.ProC.MaximalQuotients.ResidualQuotient
public import Nyll.ProCGroups.ProC.MaximalQuotients.UniversalProperty
public import Nyll.ProCGroups.FiniteGroups.StandardClasses
public import Nyll.ProCGroups.ProC.Quotients.ClosedNormal
public import Nyll.ProCGroups.Topologies.TopologicallyCharacteristicSubgroups

public import Nyll.ProCGroups.ProC.MaximalQuotients.ResidualAllPrimes

/-!
# The actual maximal abelian pro-Σ quotient

We first take the full topological abelianization, then its existing maximal pro-Σ residual
quotient. The projection, its kernel, the universal property, and functorial maps are
constructed from those two actual quotients.

This generalizes the existing `MaximalAbelianProP` construction without changing its source.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.Abelian

open ProC

universe u

/-- The maximal pro-Σ quotient of the full topological abelianization. -/
abbrev AbelianProSigmaQuotient (sigma : Set ℕ)
    (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :=
  TopologicalAbelianization G ⧸
    proCResidualCore (FiniteGroupClass.sigmaGroup sigma) (TopologicalAbelianization G)

namespace AbelianProSigmaQuotient

variable (sigma : Set ℕ)
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The canonical continuous projection to the maximal abelian pro-Σ quotient. -/
def mk : G →ₜ* AbelianProSigmaQuotient sigma G :=
  { toMonoidHom :=
      (QuotientGroup.mk'
        (proCResidualCore (FiniteGroupClass.sigmaGroup sigma) (TopologicalAbelianization G))).comp
          (TopologicalAbelianization.mk G)
    continuous_toFun := QuotientGroup.continuous_mk.comp
      (TopologicalAbelianization.mkₜ G).continuous_toFun }

/-- Both quotient projections are surjective. -/
theorem surjective_mk : Function.Surjective (mk sigma G) :=
  (QuotientGroup.mk'_surjective _).comp (TopologicalAbelianization.surjective_mk G)

/-- The closed kernel of the canonical projection. -/
def kernel : Subgroup G := (mk sigma G).toMonoidHom.ker

instance kernel_normal : (kernel sigma G).Normal :=
  MonoidHom.normal_ker (mk sigma G).toMonoidHom

instance instT2Space : T2Space (AbelianProSigmaQuotient sigma G) := by
  have : IsClosed
      (proCResidualCore (FiniteGroupClass.sigmaGroup sigma) (TopologicalAbelianization G) :
        Set (TopologicalAbelianization G)) := proCResidualCore_isClosed _ _
  infer_instance

/-- Closedness is inherited from the kernel of a continuous map to a Hausdorff group. -/
theorem kernel_isClosed : IsClosed (kernel sigma G : Set G) :=
  ContinuousMonoidHom.isClosed_ker (mk sigma G)

/-- A kernel element is exactly an element whose canonical class is one. -/
@[simp] theorem mem_kernel {x : G} : x ∈ kernel sigma G ↔ mk sigma G x = 1 := Iff.rfl

variable {G}

/-- Maps out of the maximal abelian pro-Σ quotient are determined on representatives. -/
@[ext] theorem hom_ext
    {A : Type u} [Group A] [TopologicalSpace A]
    {f g : AbelianProSigmaQuotient sigma G →ₜ* A}
    (h : ∀ x : G, f (mk sigma G x) = g (mk sigma G x)) : f = g := by
  ext q
  obtain ⟨x, rfl⟩ := surjective_mk sigma G q
  exact h x

variable [CompactSpace G]

/-- Every continuous homomorphism to a Hausdorff abelian pro-Σ group descends. -/
noncomputable def lift
    {A : Type u} [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A] [T2Space A]
    (f : G →ₜ* A) (hA : HasOpenNormalBasisInClass (FiniteGroupClass.sigmaGroup sigma) A) :
    AbelianProSigmaQuotient sigma G →ₜ* A :=
  lift_proCResidualCoreQuotient ((FiniteGroupClass.sigmaGroup_fullFormation sigma).hereditary)
    (TopologicalAbelianization.lift f) hA

/-- The descended map applies the original map to representatives. -/
@[simp] theorem lift_apply_mk
    {A : Type u} [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A] [T2Space A]
    (f : G →ₜ* A) (hA : HasOpenNormalBasisInClass (FiniteGroupClass.sigmaGroup sigma) A)
    (x : G) : lift sigma f hA (mk sigma G x) = f x := rfl

/-- The actual kernel is killed by every continuous map to a Hausdorff abelian pro-Σ group. -/
theorem kernel_le_ker
    {A : Type u} [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A] [T2Space A]
    (f : G →ₜ* A) (hA : HasOpenNormalBasisInClass (FiniteGroupClass.sigmaGroup sigma) A) :
    kernel sigma G ≤ f.toMonoidHom.ker := by
  intro x hx
  change f x = 1
  rw [← lift_apply_mk sigma f hA x, (mem_kernel sigma G).mp hx, map_one]

/-- The universal property as an actual equivalence of continuous Hom sets. -/
noncomputable def homEquiv
    (A : Type u) [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A] [T2Space A]
    (hA : HasOpenNormalBasisInClass (FiniteGroupClass.sigmaGroup sigma) A) :
    (AbelianProSigmaQuotient sigma G →ₜ* A) ≃ (G →ₜ* A) where
  toFun f := f.comp (mk sigma G)
  invFun f := lift sigma f hA
  left_inv f := by
    apply hom_ext
    intro x
    rfl
  right_inv f := by
    ext x
    rfl

variable {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

/-- A continuous homomorphism induces the map of the two actual quotient groups. -/
noncomputable def map (f : G →ₜ* H) :
    AbelianProSigmaQuotient sigma G →ₜ* AbelianProSigmaQuotient sigma H :=
  QuotientGroup.mapContinuousMonoidHom
    (N := proCResidualCore (FiniteGroupClass.sigmaGroup sigma) (TopologicalAbelianization G))
    (M := proCResidualCore (FiniteGroupClass.sigmaGroup sigma) (TopologicalAbelianization H))
    (TopologicalAbelianization.map f)
    (Subgroup.map_le_iff_le_comap.mp
      (map_proCResidualCore_le_of_continuousMonoidHom
        (FiniteGroupClass.sigmaGroup_fullFormation sigma).hereditary
        (TopologicalAbelianization.map f)))

/-- Functoriality on the original group representatives. -/
@[simp] theorem map_apply_mk (f : G →ₜ* H) (x : G) :
    map sigma f (mk sigma G x) = mk sigma H (f x) := rfl

/-- Continuous homomorphisms preserve the actual abelian pro-Σ kernels. -/
theorem map_kernel_le (f : G →ₜ* H) :
    (kernel sigma G).map f.toMonoidHom ≤ kernel sigma H := by
  rintro y ⟨x, hx, rfl⟩
  change mk sigma H (f x) = 1
  rw [← map_apply_mk, (mem_kernel sigma G).mp hx, map_one]

/-- The induced map of the identity is the identity. -/
@[simp] theorem map_id : map sigma (ContinuousMonoidHom.id G) =
    ContinuousMonoidHom.id (AbelianProSigmaQuotient sigma G) := by
  apply hom_ext
  intro x
  rfl

/-- The maps of actual abelian pro-Σ quotients respect composition. -/
@[simp] theorem map_comp [CompactSpace H]
    {K : Type u} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    (g : H →ₜ* K) (f : G →ₜ* H) :
    map sigma (g.comp f) = (map sigma g).comp (map sigma f) := by
  apply hom_ext
  intro x
  rfl

variable (G) [T2Space G] [TotallyDisconnectedSpace G]

instance instTotallyDisconnectedSpace :
    TotallyDisconnectedSpace (AbelianProSigmaQuotient sigma G) := by
  have : TotallyDisconnectedSpace (TopologicalAbelianization G) :=
    ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
      (Subgroup.closedCommutator G) (Subgroup.isClosed_closedCommutator G)
  exact ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
    (proCResidualCore (FiniteGroupClass.sigmaGroup sigma) (TopologicalAbelianization G))
    (proCResidualCore_isClosed _ _)

/-- For a profinite source, the constructed abelian quotient really is pro-Σ. -/
theorem hasOpenNormalBasisInClass :
    HasOpenNormalBasisInClass (FiniteGroupClass.sigmaGroup sigma)
      (AbelianProSigmaQuotient sigma G) := by
  have : TotallyDisconnectedSpace (TopologicalAbelianization G) :=
    ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
      (Subgroup.closedCommutator G) (Subgroup.isClosed_closedCommutator G)
  exact proCResidualCoreQuotient_hasOpenNormalBasisInClass
    (FiniteGroupClass.sigmaGroup_formation sigma)

/-- Allowing every prime retains the full topological abelianization of a
profinite group. This is the original projection, with no chosen comparison. -/
theorem lift_mk_bijective_of_contains_primes
    (hsigma : ∀ p : ℕ, p.Prime → p ∈ sigma) :
    Function.Bijective (TopologicalAbelianization.lift (mk sigma G)) := by
  have : TotallyDisconnectedSpace (TopologicalAbelianization G) :=
    ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
      (Subgroup.closedCommutator G) (Subgroup.isClosed_closedCommutator G)
  have h : (TopologicalAbelianization.lift (mk sigma G)).toMonoidHom =
      QuotientGroup.mk'
        (proCResidualCore (FiniteGroupClass.sigmaGroup sigma)
          (TopologicalAbelianization G)) := by
    apply MonoidHom.ext
    intro a
    obtain ⟨g, rfl⟩ := TopologicalAbelianization.surjective_mk G a
    rfl
  change Function.Bijective (TopologicalAbelianization.lift (mk sigma G)).toMonoidHom
  rw [h]
  refine ⟨?_, QuotientGroup.mk'_surjective _⟩
  rw [← MonoidHom.ker_eq_bot_iff, QuotientGroup.ker_mk']
  exact proCResidualCore_sigma_eq_bot_of_contains_primes sigma hsigma


end AbelianProSigmaQuotient

end ProCGroups.Abelian
