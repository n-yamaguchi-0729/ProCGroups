/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.ArithmeticMixedQuotient
public import Nyll.ProCGroups.Abelian.MixedPadicCharacters
public import Nyll.ProCGroups.ProC.MaximalQuotients.ResidualMonotonicity
public import Nyll.ProCGroups.FiniteGroups.PrimeSigma
public import Nyll.ProCGroups.FiniteGroups.SigmaMonotonicity
public import Nyll.ProCGroups.Topologies.TopologicallyCharacteristicSubgroups

/-!+# Sigma mixed quotients and their integral characters

The first abelian layer remains unrestricted. The kernel is the inverse image
of the pro-Sigma residual core in the full abelianization of the closed
commutator. For every prime in Sigma, inclusion of finite-group classes gives
the actual map to the previously constructed mixed pro-p quotient. The same
kernel comparison supplies integral characters on all abelian cover subgroups.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.Abelian.MixedAbelianProSigma

open ProC

universe u v

variable (sigma : Set ℕ)
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The actual residual kernel in the closed commutator. -/
def derivedResidual (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    Subgroup (Subgroup.closedCommutator G) :=
  (proCResidualCore (FiniteGroupClass.sigmaGroup sigma)
    (TopologicalAbelianization (Subgroup.closedCommutator G))).comap
      (TopologicalAbelianization.mk (Subgroup.closedCommutator G))

/-- The Sigma mixed kernel inside the original geometric group. -/
def kernel (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] : Subgroup G :=
  (derivedResidual sigma G).map (Subgroup.closedCommutator G).subtype

/-- The full first abelian quotient survives the Sigma mixed quotient. -/
theorem kernel_le_closedCommutator : kernel sigma G ≤ Subgroup.closedCommutator G := by
  rintro x ⟨d, _, rfl⟩
  exact d.property

/-- Enlarging the prime set decreases the actual mixed kernel. -/
theorem kernel_antitone {tau : Set ℕ} (h : sigma ⊆ tau) :
    kernel tau G ≤ kernel sigma G := by
  rintro x ⟨d, hd, rfl⟩
  refine ⟨d, ?_, rfl⟩
  exact proCResidualCore_antitone
    (fun hQ => FiniteGroupClass.sigmaGroup_mono h hQ) hd

/-- The Sigma kernel is killed by the mixed pro-p projection whenever `p ∈ Sigma`. -/
theorem kernel_le_proP (p : ℕ) [Fact p.Prime] (hp : p ∈ sigma) :
    kernel sigma G ≤ MixedAbelianProP.kernel p G := by
  have hResidual :
      proCResidualCore (FiniteGroupClass.sigmaGroup sigma)
          (TopologicalAbelianization (Subgroup.closedCommutator G)) ≤
        proCResidualCore (FiniteGroupClass.pGroup p)
          (TopologicalAbelianization (Subgroup.closedCommutator G)) := by
    apply proCResidualCore_antitone
    intro Q _ hQ
    exact FiniteGroupClass.sigmaGroup_mono (Set.singleton_subset_iff.mpr hp)
      ((FiniteGroupClass.sigmaGroup_singleton_iff_pGroup p Q).mpr hQ)
  rintro x ⟨d, hd, rfl⟩
  refine ⟨d, ?_, rfl⟩
  change AbelianProPQuotient.mk p (Subgroup.closedCommutator G) d = 1
  exact (QuotientGroup.eq_one_iff
    (N := proCResidualCore (FiniteGroupClass.pGroup p)
      (TopologicalAbelianization (Subgroup.closedCommutator G)))
    (TopologicalAbelianization.mk (Subgroup.closedCommutator G) d)).mpr (hResidual hd)

variable [CompactSpace G]

/-- Actual continuous maps preserve the Sigma mixed kernel. -/
theorem map_kernel_le
    {G' : Type u} [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G']
    (f : G →ₜ* G') : (kernel sigma G).map f.toMonoidHom ≤ kernel sigma G' := by
  have : CompactSpace (Subgroup.closedCommutator G) :=
    (Subgroup.isClosed_closedCommutator G).isClosedEmbedding_subtypeVal.compactSpace
  rintro y ⟨x, ⟨d, hd, rfl⟩, rfl⟩
  refine ⟨MixedAbelianProP.derivedMap f d, ?_, rfl⟩
  exact map_proCResidualCore_le_of_continuousMonoidHom
    (FiniteGroupClass.sigmaGroup_fullFormation sigma).hereditary
    (TopologicalAbelianization.map (MixedAbelianProP.derivedMap f))
    ⟨TopologicalAbelianization.mk (Subgroup.closedCommutator G) d, hd, rfl⟩

instance kernel_normal : (kernel sigma G).Normal := by
  refine ⟨?_⟩
  intro x hx g
  let c : G →ₜ* G :=
    { toMonoidHom := (MulAut.conj g).toMonoidHom
      continuous_toFun := IsTopologicalGroup.continuous_conj (G := G) g }
  exact map_kernel_le sigma c ⟨x, hx, rfl⟩

/-- Closedness of the concrete Sigma mixed kernel. -/
theorem kernel_isClosed [T2Space G] : IsClosed (kernel sigma G : Set G) := by
  have : CompactSpace (Subgroup.closedCommutator G) :=
    (Subgroup.isClosed_closedCommutator G).isClosedEmbedding_subtypeVal.compactSpace
  have hclosed : IsClosed (derivedResidual sigma G : Set (Subgroup.closedCommutator G)) :=
    (proCResidualCore_isClosed (FiniteGroupClass.sigmaGroup sigma)
      (TopologicalAbelianization (Subgroup.closedCommutator G))).preimage
        (TopologicalAbelianization.mkₜ (Subgroup.closedCommutator G)).continuous_toFun
  change IsClosed ((Subgroup.closedCommutator G).subtype ''
    (derivedResidual sigma G : Set (Subgroup.closedCommutator G)))
  exact (hclosed.isCompact.image
    (show Continuous ((Subgroup.closedCommutator G).subtype :
      Subgroup.closedCommutator G → G) from continuous_subtype_val)).isClosed

/-- The actual geometric Sigma abelian-by-abelian quotient. -/
abbrev Quotient := G ⧸ kernel sigma G

/-- The Sigma mixed kernel restricted to an actual cover subgroup. -/
def coverKernel (H : Subgroup G) : Subgroup H := (kernel sigma G).subgroupOf H

instance coverKernel_normal (H : Subgroup G) : (coverKernel sigma H).Normal := by
  dsimp [coverKernel]
  infer_instance

/-- The actual Sigma mixed cover quotient. -/
abbrev CoverQuotient (H : Subgroup G) := H ⧸ coverKernel sigma H

/-- The quotient map on the actual cover subgroup. -/
def coverMk (H : Subgroup G) : H →ₜ* CoverQuotient sigma H :=
  { toMonoidHom := QuotientGroup.mk' (coverKernel sigma H)
    continuous_toFun := QuotientGroup.continuous_mk }

/-- Every integral p-adic character on an abelian cover kills the Sigma kernel. -/
theorem coverKernel_le_ker_padic (p : ℕ) [Fact p.Prime] (hp : p ∈ sigma)
    {H : Subgroup G} (hH : Subgroup.closedCommutator G ≤ H)
    (χ : H →ₜ* Multiplicative ℤ_[p]) : coverKernel sigma H ≤ χ.toMonoidHom.ker := by
  intro x hx
  exact MixedAbelianProP.coverKernel_le_ker_padic p hH χ (kernel_le_proP sigma p hp hx)

/-- Integral characters descend to the Sigma mixed cover by the proved kernel inclusion. -/
def descendPadic (p : ℕ) [Fact p.Prime] (hp : p ∈ sigma)
    {H : Subgroup G} (hH : Subgroup.closedCommutator G ≤ H)
    (χ : H →ₜ* Multiplicative ℤ_[p]) : CoverQuotient sigma H →ₜ* Multiplicative ℤ_[p] :=
  QuotientGroup.liftₜ (coverKernel sigma H) χ (coverKernel_le_ker_padic sigma p hp hH χ)

/-- The integral comparison for Sigma covers is literal precomposition with their quotient map. -/
def padicCharacterLinearEquiv (p : ℕ) [Fact p.Prime] (hp : p ∈ sigma)
    {H : Subgroup G} (hH : Subgroup.closedCommutator G ≤ H) :
    letI := padicCharacterModule p H
    letI := padicCharacterModule p (CoverQuotient sigma H)
    Additive (CoverQuotient sigma H →ₜ* Multiplicative ℤ_[p]) ≃ₗ[ℤ_[p]]
      Additive (H →ₜ* Multiplicative ℤ_[p]) := by
  letI := padicCharacterModule p H
  letI := padicCharacterModule p (CoverQuotient sigma H)
  exact
    { toFun := fun χ => Additive.ofMul (χ.toMul.comp (coverMk sigma H))
      invFun := fun χ => Additive.ofMul (descendPadic sigma p hp hH χ.toMul)
      left_inv := by
        intro χ
        apply ContinuousMonoidHom.ext
        intro q
        obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (coverKernel sigma H) q
        rfl
      right_inv := fun _ => ContinuousMonoidHom.ext fun _ => rfl
      map_add' := fun _ _ => ContinuousMonoidHom.ext fun _ => rfl
      map_smul' := fun _ _ => ContinuousMonoidHom.ext fun _ => rfl }

section Arithmetic

variable {P : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]

/-- The actual geometric Sigma kernel embedded in the arithmetic group. -/
def arithmeticKernel (D : Subgroup P) : Subgroup P := (kernel sigma D).map D.subtype

variable (D : Subgroup P) [D.Normal] [CompactSpace D]

instance arithmeticKernel_normal : (arithmeticKernel sigma D).Normal := by
  refine ⟨?_⟩
  rintro x ⟨d, hd, rfl⟩ g
  let c : D →ₜ* D :=
    ContinuousMonoidHom.toContinuousMonoidHom (Subgroup.conjNormalContinuousMulEquiv D g)
  exact ⟨c d, map_kernel_le sigma c ⟨d, hd, rfl⟩, rfl⟩

/-- The arithmetic Sigma abelian-by-abelian quotient. -/
abbrev ArithmeticQuotient := P ⧸ arithmeticKernel sigma D

/-- The quotient retains actual arithmetic representatives. -/
def arithmeticMk : P →ₜ* ArithmeticQuotient sigma D :=
  { toMonoidHom := QuotientGroup.mk' (arithmeticKernel sigma D)
    continuous_toFun := QuotientGroup.continuous_mk }

omit [D.Normal] [CompactSpace D] in
/-- The arithmetic Sigma kernel is contained in the mixed pro-p kernel. -/
theorem arithmeticKernel_le_proP (p : ℕ) [Fact p.Prime] (hp : p ∈ sigma) :
    arithmeticKernel sigma D ≤ MixedAbelianProP.arithmeticKernel p D := by
  rintro x ⟨d, hd, rfl⟩
  exact ⟨d, kernel_le_proP sigma p hp hd, rfl⟩

/-- The canonical arithmetic Sigma-to-p mixed quotient map. -/
def arithmeticToProP (p : ℕ) [Fact p.Prime] (hp : p ∈ sigma) :
    ArithmeticQuotient sigma D →ₜ* MixedAbelianProP.ArithmeticQuotient p D :=
  QuotientGroup.mapContinuousMonoidHom
    (N := arithmeticKernel sigma D) (M := MixedAbelianProP.arithmeticKernel p D)
    (ContinuousMonoidHom.id P) (arithmeticKernel_le_proP sigma D p hp)

/-- The arithmetic Sigma-to-p map is the identity on original representatives. -/
@[simp] theorem arithmeticToProP_apply_mk
    (p : ℕ) [Fact p.Prime] (hp : p ∈ sigma) (g : P) :
    arithmeticToProP sigma D p hp (arithmeticMk sigma D g) =
      MixedAbelianProP.arithmeticMk p D g := rfl

/-- Every arithmetic p-mixed class has the same representative in the Sigma quotient. -/
theorem arithmeticToProP_surjective (p : ℕ) [Fact p.Prime] (hp : p ∈ sigma) :
    Function.Surjective (arithmeticToProP sigma D p hp) := by
  intro q
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (MixedAbelianProP.arithmeticKernel p D) q
  exact ⟨arithmeticMk sigma D g, rfl⟩

omit [D.Normal] in
/-- The embedded geometric Sigma kernel is closed in a Hausdorff arithmetic group. -/
theorem arithmeticKernel_isClosed [T2Space P] :
    IsClosed (arithmeticKernel sigma D : Set P) := by
  change IsClosed (D.subtype '' (kernel sigma D : Set D))
  exact ((kernel_isClosed sigma (G := D)).isCompact.image
    (show Continuous (D.subtype : D → P) from continuous_subtype_val)).isClosed

instance arithmeticQuotient_t2Space [T2Space P] : T2Space (ArithmeticQuotient sigma D) := by
  have : IsClosed (arithmeticKernel sigma D : Set P) := arithmeticKernel_isClosed sigma D
  infer_instance

section OriginalProjection

variable {Γ : Type v} [Group Γ] [TopologicalSpace Γ]

/-- The original marked arithmetic projection descends to the actual Sigma mixed quotient. -/
def arithmeticProjection (π : P →ₜ* Γ) [CompactSpace π.toMonoidHom.ker] :
    ArithmeticQuotient sigma π.toMonoidHom.ker →ₜ* Γ :=
  QuotientGroup.liftₜ (arithmeticKernel sigma π.toMonoidHom.ker) π (by
    rintro x ⟨d, _, rfl⟩
    exact d.property)

/-- The descended map retains the same original arithmetic image. -/
@[simp] theorem arithmeticProjection_apply_mk
    (π : P →ₜ* Γ) [CompactSpace π.toMonoidHom.ker] (g : P) :
    arithmeticProjection sigma π (arithmeticMk sigma π.toMonoidHom.ker g) = π g := rfl

/-- The geometric image is exactly the kernel of the retained marked arithmetic projection. -/
theorem arithmeticProjection_ker
    (π : P →ₜ* Γ) [CompactSpace π.toMonoidHom.ker] :
    (arithmeticProjection sigma π).toMonoidHom.ker =
      π.toMonoidHom.ker.map (arithmeticMk sigma π.toMonoidHom.ker).toMonoidHom :=
  QuotientGroup.ker_lift (arithmeticKernel sigma π.toMonoidHom.ker) π.toMonoidHom
    (by rintro x ⟨d, _, rfl⟩; exact d.property)

/-- The Sigma-to-p comparison preserves the original marked arithmetic projection. -/
theorem arithmeticProjection_comp_toProP
    (π : P →ₜ* Γ) [CompactSpace π.toMonoidHom.ker]
    (p : ℕ) [Fact p.Prime] (hp : p ∈ sigma) :
    (MixedAbelianProP.arithmeticProjection p π).comp
        (arithmeticToProP sigma π.toMonoidHom.ker p hp) = arithmeticProjection sigma π := by
  apply ContinuousMonoidHom.ext
  intro q
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (arithmeticKernel sigma π.toMonoidHom.ker) q
  rfl

end OriginalProjection

end Arithmetic

end ProCGroups.Abelian.MixedAbelianProSigma
