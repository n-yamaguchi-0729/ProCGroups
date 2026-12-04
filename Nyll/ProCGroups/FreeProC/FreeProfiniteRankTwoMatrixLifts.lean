/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.ProfiniteAbelianCoordinates
public import Nyll.ProCGroups.FreeProC.ProfiniteBasisPowers
public import Nyll.ProCGroups.FreeProC.FreeProfiniteMetabelianUnitPowers
public import Nyll.ProCGroups.FiniteStepSolvableQuotients.MetabelianAbelianEquivalence
public import Nyll.ProCGroups.FreeProC.ProfiniteNielsenShears
public import Nyll.ProCGroups.Completion.ProfiniteMatrixTwoFactorization
public import Nyll.ProCGroups.FiniteStepSolvableQuotients.ActualMetabelianAbelianization

/-! # Rank-two matrix lifts on the actual free profinite group -/

public section

noncomputable section

namespace ProCGroups.FreeProC

open ProCGroups.Completion ProCGroups.Abelian ProCGroups.FiniteStepSolvableQuotients Matrix
open scoped Matrix commutatorElement

universe u

/-- The coordinate product for a rank-two basis in the given carrier universe. -/
abbrev ProfiniteRankTwoCoordinates :=
  ULift.{u} (Fin 2) → ULift.{u} (Multiplicative ProfiniteInteger)

local instance : TotallyDisconnectedSpace (ULift.{u} (Multiplicative ProfiniteInteger)) :=
  Homeomorph.ulift.isEmbedding.isTotallyDisconnected_range.mp
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)

/-- The additive readings of the two profinite coordinates. -/
def profiniteRankTwoVector (x : ProfiniteRankTwoCoordinates.{u}) : Fin 2 → ProfiniteInteger :=
  fun i => (x (ULift.up i)).down.toAdd

private theorem rankTwoVector_injective :
    Function.Injective (profiniteRankTwoVector.{u}) := by
  intro x y h
  funext z
  exact ULift.ext (Multiplicative.ext (congrFun h z.down))

private theorem rankTwoVector_basis (j : Fin 2) :
    profiniteRankTwoVector.{u} (profiniteBasisVector (ULift.up j)) = Pi.single j 1 := by
  classical
  unfold profiniteRankTwoVector profiniteBasisVector
  funext i
  by_cases hi : i = j
  · subst i
    rw [Pi.single_eq_same]
    exact congrArg (fun z : ULift.{u} (Multiplicative ProfiniteInteger) => z.down.toAdd)
      (@Pi.mulSingle_eq_same (ULift.{u} (Fin 2))
        (fun _ => ULift.{u} (Multiplicative ProfiniteInteger)) _ (Classical.decEq _)
        (ULift.up j) (ULift.up (Multiplicative.ofAdd 1)))
  · rw [Pi.single_eq_of_ne hi]
    exact congrArg (fun z : ULift.{u} (Multiplicative ProfiniteInteger) => z.down.toAdd)
      (@Pi.mulSingle_eq_of_ne (ULift.{u} (Fin 2))
        (fun _ => ULift.{u} (Multiplicative ProfiniteInteger)) _ (Classical.decEq _)
        (ULift.up j) (ULift.up i) (fun h => hi (congrArg ULift.down h))
        (ULift.up (Multiplicative.ofAdd 1)))

private theorem pow_profiniteIntegerCoordinate (a b : ProfiniteInteger) :
    profinitePowerHom (Multiplicative.ofAdd a) (Multiplicative.ofAdd b) =
      Multiplicative.ofAdd (a * b) := by
  have ho : profinitePowerHom (Multiplicative.ofAdd (1 : ProfiniteInteger)) =
      ContinuousMonoidHom.id (Multiplicative ProfiniteInteger) :=
    (existsUnique_profinitePowerHom _).unique (profinitePowerHom_int _) (by
      intro n
      exact multiplicativeIntToProCInteger_zpow_one (C := FiniteGroupClass.allFinite) n)
  have ha (z : ProfiniteInteger) :
      profinitePowerHom (Multiplicative.ofAdd (1 : ProfiniteInteger))
        (Multiplicative.ofAdd z) = Multiplicative.ofAdd z := DFunLike.congr_fun ho _
  have h := profinitePowerHom_mul (Multiplicative.ofAdd (1 : ProfiniteInteger)) a b
  exact (congrArg (fun w => profinitePowerHom w (Multiplicative.ofAdd b)) (ha a)).symm.trans
    (h.trans (ha (a * b)))

private theorem rankTwoVector_power (x : ProfiniteRankTwoCoordinates.{u})
    (a : ProfiniteInteger) :
    profiniteRankTwoVector (profinitePowerHom x (Multiplicative.ofAdd a)) =
      fun i => profiniteRankTwoVector x i * a := by
  funext i
  let f : ProfiniteRankTwoCoordinates.{u} →ₜ* Multiplicative ProfiniteInteger :=
    { toMonoidHom := MulEquiv.ulift.toMonoidHom.comp (Pi.evalMonoidHom _ (ULift.up i))
      continuous_toFun := continuous_uliftDown.comp (continuous_apply (ULift.up i)) }
  change (f (profinitePowerHom x (Multiplicative.ofAdd a))).toAdd = _
  rw [map_profinitePowerHom]
  have h := pow_profiniteIntegerCoordinate (f x).toAdd a
  exact congrArg Multiplicative.toAdd h

private def rankTwoMatrixAction (A : Matrix (Fin 2) (Fin 2) ProfiniteInteger) :
    ProfiniteRankTwoCoordinates.{u} →ₜ* ProfiniteRankTwoCoordinates.{u} where
  toFun v i := ULift.up (Multiplicative.ofAdd ((A *ᵥ profiniteRankTwoVector v) i.down))
  map_one' := by
    funext i
    apply ULift.ext
    apply Multiplicative.ext
    exact congrFun (Matrix.mulVec_zero A) i.down
  map_mul' x y := by
    funext i
    apply ULift.ext
    apply Multiplicative.ext
    exact congrFun
      (Matrix.mulVec_add A (profiniteRankTwoVector x) (profiniteRankTwoVector y)) i.down
  continuous_toFun := by
    apply continuous_pi
    intro i
    apply continuous_uliftUp.comp (continuous_ofAdd.comp ?_)
    change Continuous (fun v : ProfiniteRankTwoCoordinates.{u} =>
      ∑ j : Fin 2, A i.down j * (v (ULift.up j)).down.toAdd)
    exact continuous_finsetSum _ (fun j _ => continuous_const.mul
      (continuous_toAdd.comp (continuous_uliftDown.comp (continuous_apply (ULift.up j)))))

private theorem rankTwoVector_matrixAction (A : Matrix (Fin 2) (Fin 2) ProfiniteInteger)
    (x : ProfiniteRankTwoCoordinates.{u}) :
    profiniteRankTwoVector (rankTwoMatrixAction A x) = A *ᵥ profiniteRankTwoVector x := rfl

variable {P : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
  [CompactSpace P] [T2Space P] [TotallyDisconnectedSpace P]
variable {μ : ULift.{u} (Fin 2) → P}
variable (hμ : IsFreeProCGroup (C := (FiniteGroupClass.allFinite : FiniteGroupClass.{u})) μ)
variable (c : TopologicalAbelianization P ≃ₜ* ProfiniteRankTwoCoordinates.{u})
variable (hc : ∀ j, c (TopologicalAbelianization.mk P (μ j)) = profiniteBasisVector j)

/-- The matrix on the original topological abelianization, in the given
profinite coordinates. -/
def HasProfiniteRankTwoMatrix
    (e : P ≃ₜ* P) (A : Matrix (Fin 2) (Fin 2) ProfiniteInteger) : Prop :=
  ∀ p : P, profiniteRankTwoVector (c (TopologicalAbelianization.mk P (e p))) =
    A *ᵥ profiniteRankTwoVector (c (TopologicalAbelianization.mk P p))

include hμ in
private theorem hasMatrix_of_basis (e : P ≃ₜ* P)
    (A : Matrix (Fin 2) (Fin 2) ProfiniteInteger)
    (h : ∀ j, profiniteRankTwoVector (c (TopologicalAbelianization.mk P (e (μ j)))) =
      A *ᵥ profiniteRankTwoVector (c (TopologicalAbelianization.mk P (μ j)))) :
    HasProfiniteRankTwoMatrix c e A := by
  let f := (ContinuousMonoidHom.toContinuousMonoidHom c).comp (TopologicalAbelianization.mkₜ P)
  let g := f.comp (ContinuousMonoidHom.toContinuousMonoidHom e)
  let k := (rankTwoMatrixAction A).comp f
  have he : g.toMonoidHom = k.toMonoidHom := by
    apply hμ.hom_ext ProC.hasOpenNormalBasisInClass_allFinite g.continuous k.continuous
    intro i
    apply rankTwoVector_injective
    change profiniteRankTwoVector (c (TopologicalAbelianization.mk P (e (μ i)))) =
      profiniteRankTwoVector (rankTwoMatrixAction A (c (TopologicalAbelianization.mk P (μ i))))
    rw [rankTwoVector_matrixAction]
    exact h i
  intro x
  have hx := congrArg profiniteRankTwoVector (DFunLike.congr_fun he x)
  change profiniteRankTwoVector (c (TopologicalAbelianization.mk P (e x))) =
    profiniteRankTwoVector (rankTwoMatrixAction A (c (TopologicalAbelianization.mk P x))) at hx
  rw [rankTwoVector_matrixAction] at hx
  exact hx

omit [CompactSpace P] [T2Space P] [TotallyDisconnectedSpace P] in
private theorem hasMatrix_comp {e f : P ≃ₜ* P}
    {A B : Matrix (Fin 2) (Fin 2) ProfiniteInteger}
    (he : HasProfiniteRankTwoMatrix c e A) (hf : HasProfiniteRankTwoMatrix c f B) :
    HasProfiniteRankTwoMatrix c (f.trans e) (A * B) := by
  intro x
  change profiniteRankTwoVector (c (TopologicalAbelianization.mk P (e (f x)))) = _
  rw [he, hf, Matrix.mulVec_mulVec]

include hμ hc in
private theorem exists_transvectionLift (i j : Fin 2) (hij : i ≠ j) (a : ProfiniteInteger) :
    ∃ e : P ≃ₜ* P, HasProfiniteRankTwoMatrix c e (transvection i j a) ∧
      e ⁅μ (ULift.up 0), μ (ULift.up 1)⁆ = ⁅μ (ULift.up 0), μ (ULift.up 1)⁆ := by
  classical
  obtain ⟨e, hgen, hl, hr⟩ := exists_freeProfinite_nielsenRightShear hμ
    (ULift.up i) (ULift.up j) (fun h => hij (congrArg ULift.down h)) a
  refine ⟨e, hasMatrix_of_basis hμ c e _ ?_, ?_⟩
  · intro k
    let f := (ContinuousMonoidHom.toContinuousMonoidHom c).comp (TopologicalAbelianization.mkₜ P)
    have hpow : c (TopologicalAbelianization.mk P
        (profinitePowerHom (μ (ULift.up i)) (Multiplicative.ofAdd a))) =
        profinitePowerHom (profiniteBasisVector (ULift.up i)) (Multiplicative.ofAdd a) := by
      change f (profinitePowerHom (μ (ULift.up i)) (Multiplicative.ofAdd a)) = _
      rw [map_profinitePowerHom]
      exact congrArg (fun x => profinitePowerHom x (Multiplicative.ofAdd a)) (hc (ULift.up i))
    rcases k with ⟨k⟩
    rw [hgen, hc, rankTwoVector_basis]
    by_cases hk : k = j
    · subst k
      rw [ite_eq_left rfl, map_mul, map_mul, hc, hpow]
      change profiniteRankTwoVector (profiniteBasisVector (ULift.up j)) +
        profiniteRankTwoVector (profinitePowerHom (profiniteBasisVector (ULift.up i))
          (Multiplicative.ofAdd a)) = (transvection i j a) *ᵥ Pi.single j 1
      rw [rankTwoVector_power, rankTwoVector_basis, rankTwoVector_basis]
      rw [Matrix.transvection, Matrix.add_mulVec, Matrix.one_mulVec,
        Matrix.single_mulVec_eq, Pi.single_eq_same, mul_one]
      let b : Fin 2 → ProfiniteInteger := Pi.single i 1
      have hscale : (fun k : Fin 2 => b k * a) = a • b := by
        funext k
        exact mul_comm _ _
      change Pi.single j 1 + (fun k : Fin 2 => b k * a) = Pi.single j 1 + a • b
      rw [hscale]
    · have hk' : (ULift.up k : ULift.{u} (Fin 2)) ≠ ULift.up j :=
        fun h => hk (congrArg ULift.down h)
      rw [ite_eq_right hk', hc, rankTwoVector_basis]
      rw [Matrix.transvection, Matrix.add_mulVec, Matrix.one_mulVec,
        Matrix.single_mulVec_eq, Pi.single_eq_of_ne (Ne.symm hk), mul_zero, zero_smul, add_zero]
  · fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact hl
    · exact hr
    · exact (hij rfl).elim

include hμ hc in
private theorem exists_diagonalLift (v : Fin 2 → ProfiniteIntegerˣ) :
    ∃ e : P ≃ₜ* P,
      HasProfiniteRankTwoMatrix c e (Matrix.diagonal fun j => (v j : ProfiniteInteger)) := by
  obtain ⟨e, he⟩ := exists_freeProfinite_basisPowerEquiv hμ (fun k => v k.down)
  refine ⟨e, hasMatrix_of_basis hμ c e _ ?_⟩
  intro k
  let f := (ContinuousMonoidHom.toContinuousMonoidHom c).comp (TopologicalAbelianization.mkₜ P)
  rw [he]
  change profiniteRankTwoVector
    (f (profinitePowerHom (μ k) (Multiplicative.ofAdd (v k.down : ProfiniteInteger)))) = _
  rw [map_profinitePowerHom]
  have hk : f (μ k) = profiniteBasisVector k := hc k
  rw [hk, hc, rankTwoVector_power]
  rcases k with ⟨k⟩
  rw [rankTwoVector_basis, Matrix.mulVec_single_one]
  funext j
  by_cases hj : j = k
  · subst j
    rw [Pi.single_eq_same, Matrix.col_apply, Matrix.diagonal_apply_eq, one_mul]
  · rw [Pi.single_eq_of_ne hj, Matrix.col_apply, Matrix.diagonal_apply_ne _ hj, zero_mul]

private theorem fin_two_diagonal_eq (a b : ProfiniteInteger) :
    (Matrix.diagonal ![a, b] : Matrix (Fin 2) (Fin 2) ProfiniteInteger) = !![a, 0; 0, b] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

include hμ hc in
/-- Every invertible matrix on the actual rank-two profinite abelianization
lifts to a continuous automorphism of the original free profinite group. -/
theorem exists_freeProfinite_rankTwoMatrixLift
    (A : Matrix (Fin 2) (Fin 2) ProfiniteInteger) (hA : IsUnit A.det) :
    ∃ e : P ≃ₜ* P, HasProfiniteRankTwoMatrix c e A := by
  obtain ⟨t, s, z, u, d, _, hA'⟩ := exists_transvection_diagonal_factorization_profiniteInteger A hA
  obtain ⟨et, ht, _⟩ := exists_transvectionLift hμ c hc 0 1 (by decide) t
  obtain ⟨es, hs, _⟩ := exists_transvectionLift hμ c hc 1 0 (by decide) s
  obtain ⟨ez, hz, _⟩ := exists_transvectionLift hμ c hc 0 1 (by decide) z
  obtain ⟨ed, hd⟩ := exists_diagonalLift hμ c hc ![u, u⁻¹ * d]
  have hd' : HasProfiniteRankTwoMatrix c ed
      !![(u : ProfiniteInteger), 0; 0, (↑(u⁻¹ * d) : ProfiniteInteger)] := by
    have h : (fun j : Fin 2 => (↑(![u, u⁻¹ * d] j) : ProfiniteInteger)) =
        ![(u : ProfiniteInteger), (↑(u⁻¹ * d) : ProfiniteInteger)] := by
      funext j
      fin_cases j <;> rfl
    rw [h, fin_two_diagonal_eq] at hd
    exact hd
  exact ⟨((ez.trans ed).trans es).trans et,
    hA'.symm ▸ hasMatrix_comp c ht (hasMatrix_comp c hs (hasMatrix_comp c hd' hz))⟩

omit [CompactSpace P] [T2Space P] [TotallyDisconnectedSpace P] in
private theorem hasMatrix_commutator_comp {e f : P ≃ₜ* P}
    {A B : Matrix (Fin 2) (Fin 2) ProfiniteInteger}
    (he : HasProfiniteRankTwoMatrix c e A) (hf : HasProfiniteRankTwoMatrix c f B)
    (hec : e ⁅μ (ULift.up 0), μ (ULift.up 1)⁆ = ⁅μ (ULift.up 0), μ (ULift.up 1)⁆)
    (hfc : f ⁅μ (ULift.up 0), μ (ULift.up 1)⁆ = ⁅μ (ULift.up 0), μ (ULift.up 1)⁆) :
    HasProfiniteRankTwoMatrix c (f.trans e) (A * B) ∧
      (f.trans e) ⁅μ (ULift.up 0), μ (ULift.up 1)⁆ = ⁅μ (ULift.up 0), μ (ULift.up 1)⁆ :=
  ⟨hasMatrix_comp c he hf, (congrArg e hfc).trans hec⟩

include hμ hc in
/-- A determinant-one matrix lifts to an actual automorphism fixing the
chosen rank-two commutator. -/
theorem exists_freeProfinite_rankTwoMatrixLift_det_one
    (A : Matrix (Fin 2) (Fin 2) ProfiniteInteger) (hA : A.det = 1) :
    ∃ e : P ≃ₜ* P, HasProfiniteRankTwoMatrix c e A ∧
      e ⁅μ (ULift.up 0), μ (ULift.up 1)⁆ = ⁅μ (ULift.up 0), μ (ULift.up 1)⁆ := by
  obtain ⟨t, s, z, u, d, hd, hfactor⟩ :=
    exists_transvection_diagonal_factorization_profiniteInteger A (hA.symm ▸ isUnit_one)
  have hd₁ : d = 1 := by
    apply Units.ext
    exact hd.trans hA
  subst d
  rw [mul_one] at hfactor
  obtain ⟨et, ht, htc⟩ := exists_transvectionLift hμ c hc 0 1 (by decide) t
  obtain ⟨es, hs, hsc⟩ := exists_transvectionLift hμ c hc 1 0 (by decide) s
  obtain ⟨ez, hz, hzc⟩ := exists_transvectionLift hμ c hc 0 1 (by decide) z
  obtain ⟨e₁, h₁, h₁c⟩ :=
    exists_transvectionLift hμ c hc 0 1 (by decide) ((u : ProfiniteInteger) - 1)
  obtain ⟨e₂, h₂, h₂c⟩ := exists_transvectionLift hμ c hc 1 0 (by decide) 1
  obtain ⟨e₃, h₃, h₃c⟩ :=
    exists_transvectionLift hμ c hc 0 1 (by decide) ((↑u⁻¹ : ProfiniteInteger) - 1)
  obtain ⟨e₄, h₄, h₄c⟩ :=
    exists_transvectionLift hμ c hc 1 0 (by decide) (-(u : ProfiniteInteger))
  obtain ⟨h₁₂, h₁₂c⟩ := hasMatrix_commutator_comp c h₁ h₂ h₁c h₂c
  obtain ⟨h₁₃, h₁₃c⟩ := hasMatrix_commutator_comp c h₁₂ h₃ h₁₂c h₃c
  obtain ⟨h₁₄, h₁₄c⟩ := hasMatrix_commutator_comp c h₁₃ h₄ h₁₃c h₄c
  rw [← Matrix.fin_two_diagonal_unit_eq_transvections] at h₁₄
  obtain ⟨hdz, hdzc⟩ := hasMatrix_commutator_comp c h₁₄ hz h₁₄c hzc
  obtain ⟨hsz, hszc⟩ := hasMatrix_commutator_comp c hs hdz hsc hdzc
  obtain ⟨he, hec⟩ := hasMatrix_commutator_comp c ht hsz htc hszc
  exact ⟨_, hfactor.symm ▸ he, hec⟩

/-- The abelian matrix of an automorphism of the actual metabelian quotient,
with coefficients read through the original abelianization. -/
def HasProfiniteMetabelianRankTwoMatrix
    (e : MaxSolvQuot P 2 ≃ₜ* MaxSolvQuot P 2)
    (A : Matrix (Fin 2) (Fin 2) ProfiniteInteger) : Prop :=
  ∀ x, profiniteRankTwoVector (c (metabelianAbelianProjection P (e x))) =
    A *ᵥ profiniteRankTwoVector (c (metabelianAbelianProjection P x))

omit [CompactSpace P] [T2Space P] [TotallyDisconnectedSpace P] in
private theorem hasMatrix_on_metabelianQuotient
    (e : P ≃ₜ* P) (A : Matrix (Fin 2) (Fin 2) ProfiniteInteger)
    (he : HasProfiniteRankTwoMatrix c e A) :
    HasProfiniteMetabelianRankTwoMatrix c
      (Subgroup.TopologicallyCharacteristic.quotientContinuousMulEquiv
        (H := topDerivedTop P 2) inferInstance e) A := by
  intro x
  obtain ⟨p, rfl⟩ := QuotientGroup.mk'_surjective (topDerivedTop P 2) x
  exact he p

include hμ hc in
/-- The native profinite metabelian quotient realizes every invertible matrix
on its actual rank-two abelianization. -/
theorem exists_freeProfinite_metabelianRankTwoMatrixLift
    (A : Matrix (Fin 2) (Fin 2) ProfiniteInteger) (hA : IsUnit A.det) :
    ∃ e : MaxSolvQuot P 2 ≃ₜ* MaxSolvQuot P 2, HasProfiniteMetabelianRankTwoMatrix c e A := by
  obtain ⟨e, he⟩ := exists_freeProfinite_rankTwoMatrixLift hμ c hc A hA
  exact ⟨_, hasMatrix_on_metabelianQuotient c e A he⟩

include hμ hc in
/-- Every determinant-one matrix is induced by an automorphism of the
actual metabelian quotient fixing the projected rank-two commutator. -/
theorem exists_freeProfinite_metabelianRankTwoMatrixLift_det_one
    (A : Matrix (Fin 2) (Fin 2) ProfiniteInteger) (hA : A.det = 1) :
    let q := toMaxSolvQuot P 2
    let w := q ⁅μ (ULift.up 0), μ (ULift.up 1)⁆
    ∃ e : MaxSolvQuot P 2 ≃ₜ* MaxSolvQuot P 2,
      HasProfiniteMetabelianRankTwoMatrix c e A ∧ e w = w := by
  intro q w
  obtain ⟨e, he, hcomm⟩ := exists_freeProfinite_rankTwoMatrixLift_det_one hμ c hc A hA
  exact ⟨_, hasMatrix_on_metabelianQuotient c e A he, congrArg q hcomm⟩

include hμ in
private theorem hasMetabelianMatrix_of_basis
    (e : MaxSolvQuot P 2 ≃ₜ* MaxSolvQuot P 2) (A : Matrix (Fin 2) (Fin 2) ProfiniteInteger)
    (h : ∀ j, let q := continuousToMaxSolvQuot P 2
      profiniteRankTwoVector (c (metabelianAbelianProjection P (e (q (μ j))))) =
      A *ᵥ profiniteRankTwoVector (c (metabelianAbelianProjection P (q (μ j))))) :
    HasProfiniteMetabelianRankTwoMatrix c e A := by
  let q := continuousToMaxSolvQuot P 2
  let f := (ContinuousMonoidHom.toContinuousMonoidHom c).comp (metabelianAbelianProjection P)
  let g := (f.comp (ContinuousMonoidHom.toContinuousMonoidHom e)).comp q
  let k := ((rankTwoMatrixAction A).comp f).comp q
  have he : g.toMonoidHom = k.toMonoidHom := by
    apply hμ.hom_ext ProC.hasOpenNormalBasisInClass_allFinite g.continuous k.continuous
    intro i
    apply rankTwoVector_injective
    change profiniteRankTwoVector (f (e (q (μ i)))) =
      profiniteRankTwoVector (rankTwoMatrixAction A (f (q (μ i))))
    rw [rankTwoVector_matrixAction]
    exact h i
  intro x
  obtain ⟨p, rfl⟩ := continuousToMaxSolvQuot_surjective P 2 x
  have hx := congrArg profiniteRankTwoVector (DFunLike.congr_fun he p)
  change profiniteRankTwoVector (f (e (q p))) =
    profiniteRankTwoVector (rankTwoMatrixAction A (f (q p))) at hx
  rw [rankTwoVector_matrixAction] at hx
  exact hx

private def rankTwoDeterminantDiagonal (a : ProfiniteInteger) :
    Matrix (Fin 2) (Fin 2) ProfiniteInteger := Matrix.diagonal ![a, 1]

private theorem rankTwoDeterminantDiagonal_mul (a b : ProfiniteInteger) :
    rankTwoDeterminantDiagonal a * rankTwoDeterminantDiagonal b =
      rankTwoDeterminantDiagonal (a * b) := by
  unfold rankTwoDeterminantDiagonal
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  fin_cases i
  · rfl
  · change 1 * (1 : ProfiniteInteger) = 1
    exact one_mul 1

private theorem rankTwoDeterminantDiagonal_one : rankTwoDeterminantDiagonal 1 = 1 := by
  unfold rankTwoDeterminantDiagonal
  rw [← Matrix.diagonal_one]
  congr 1
  funext i
  fin_cases i <;> rfl

private theorem rankTwoDeterminantDiagonal_det (a : ProfiniteInteger) :
    (rankTwoDeterminantDiagonal a).det = a := by
  unfold rankTwoDeterminantDiagonal
  rw [Matrix.det_diagonal, Fin.prod_univ_two]
  exact mul_one a

include hμ hc in
private theorem exists_peripheralDeterminantDiagonalLift (a : ProfiniteIntegerˣ) :
    let : TotallyDisconnectedSpace (MaxSolvQuot P 2) :=
      ProCGroups.totallyDisconnectedSpace_quotient_closedNormal (topDerivedTop P 2) inferInstance
    let q := continuousToMaxSolvQuot P 2
    let w := ⁅q (μ (ULift.up 0)), q (μ (ULift.up 1))⁆
    ∃ e : MaxSolvQuot P 2 ≃ₜ* MaxSolvQuot P 2,
      HasProfiniteMetabelianRankTwoMatrix c e (rankTwoDeterminantDiagonal a) ∧
      e w = profinitePowerHom w (Multiplicative.ofAdd (a : ProfiniteInteger)) := by
  intro hM q w
  obtain ⟨e, d, hx, hy, hw⟩ := exists_freeProfinite_metabelianUnitPowerCommutatorLift hμ a
  refine ⟨e, hasMetabelianMatrix_of_basis hμ c e _ ?_, hw⟩
  intro j
  let p := metabelianAbelianProjection P
  let f := (ContinuousMonoidHom.toContinuousMonoidHom c).comp p
  have hb (i : Fin 2) : f (q (μ (ULift.up i))) = profiniteBasisVector (ULift.up i) :=
    hc (ULift.up i)
  have hd : p d.val = 1 := by
    apply (metabelianAbelianizationEquiv P).injective
    rw [metabelianAbelianizationEquiv_projection, map_one]
    change d.val ∈ (TopologicalAbelianization.mkₜ (MaxSolvQuot P 2)).toMonoidHom.ker
    rw [TopologicalAbelianization.ker_mk]
    exact d.property
  rcases j with ⟨j⟩
  change profiniteRankTwoVector (f (e (q (μ (ULift.up j))))) =
    rankTwoDeterminantDiagonal a *ᵥ profiniteRankTwoVector (f (q (μ (ULift.up j))))
  rw [hb, rankTwoVector_basis, Matrix.mulVec_single_one]
  fin_cases j
  · change profiniteRankTwoVector (f (e (q (μ (ULift.up 0))))) = _
    rw [show e (q (μ (ULift.up 0))) = _ from hx, map_profinitePowerHom,
      hb, rankTwoVector_power, rankTwoVector_basis]
    funext i
    fin_cases i
    · change 1 * (a : ProfiniteInteger) = a
      exact one_mul _
    · change 0 * (a : ProfiniteInteger) = 0
      exact zero_mul _
  · change profiniteRankTwoVector (f (e (q (μ (ULift.up 1))))) = _
    rw [show e (q (μ (ULift.up 1))) = _ from hy]
    change profiniteRankTwoVector (c (p (q (μ (ULift.up 1)) * d.val))) = _
    rw [map_mul, hd, mul_one]
    change profiniteRankTwoVector (f (q (μ (ULift.up 1)))) = _
    rw [hb, rankTwoVector_basis]
    funext i
    fin_cases i <;> rfl

omit [CompactSpace P] [T2Space P] [TotallyDisconnectedSpace P] in
private theorem hasMetabelianMatrix_comp {e f : MaxSolvQuot P 2 ≃ₜ* MaxSolvQuot P 2}
    {A B : Matrix (Fin 2) (Fin 2) ProfiniteInteger}
    (he : HasProfiniteMetabelianRankTwoMatrix c e A)
    (hf : HasProfiniteMetabelianRankTwoMatrix c f B) :
    HasProfiniteMetabelianRankTwoMatrix c (f.trans e) (A * B) := by
  intro x
  change profiniteRankTwoVector (c (metabelianAbelianProjection P (e (f x)))) = _
  rw [he, hf, Matrix.mulVec_mulVec]

include hμ hc in
/-- Every invertible abelian matrix is realized on the metabelian quotient by
an actual automorphism preserving the closed cyclic commutator subgroup. -/
theorem exists_freeProfinite_metabelianRankTwoPeripheralMatrixLift
    (A : Matrix (Fin 2) (Fin 2) ProfiniteInteger) (hA : IsUnit A.det) :
    let q := continuousToMaxSolvQuot P 2
    let w := ⁅q (μ (ULift.up 0)), q (μ (ULift.up 1))⁆
    let J := (Subgroup.zpowers w).topologicalClosure
    ∃ e : MaxSolvQuot P 2 ≃ₜ* MaxSolvQuot P 2,
      HasProfiniteMetabelianRankTwoMatrix c e A ∧ J.map e.toMulEquiv.toMonoidHom = J := by
  intro q w J
  let : TotallyDisconnectedSpace (MaxSolvQuot P 2) :=
    ProCGroups.totallyDisconnectedSpace_quotient_closedNormal (topDerivedTop P 2) inferInstance
  let a := hA.unit
  let B := A * rankTwoDeterminantDiagonal (↑a⁻¹ : ProfiniteInteger)
  have hB : B.det = 1 := by
    change (A * rankTwoDeterminantDiagonal (↑a⁻¹ : ProfiniteInteger)).det = 1
    rw [Matrix.det_mul, rankTwoDeterminantDiagonal_det, ← hA.unit_spec, Units.mul_inv]
  have hBD : B * rankTwoDeterminantDiagonal (a : ProfiniteInteger) = A := by
    change A * rankTwoDeterminantDiagonal (↑a⁻¹ : ProfiniteInteger) *
      rankTwoDeterminantDiagonal (a : ProfiniteInteger) = A
    rw [mul_assoc, rankTwoDeterminantDiagonal_mul, Units.inv_mul,
      rankTwoDeterminantDiagonal_one, mul_one]
  obtain ⟨eD, hD, hwD⟩ := exists_peripheralDeterminantDiagonalLift hμ c hc a
  obtain ⟨eB, hB', hwB⟩ := exists_freeProfinite_metabelianRankTwoMatrixLift_det_one hμ c hc B hB
  let e := eD.trans eB
  have hE : HasProfiniteMetabelianRankTwoMatrix c e A :=
    hBD ▸ hasMetabelianMatrix_comp c hB' hD
  have hw : e w = profinitePowerHom w (Multiplicative.ofAdd (a : ProfiniteInteger)) := by
    change eB (eD w) = _
    rw [hwD]
    have h := map_profinitePowerHom (ContinuousMonoidHom.toContinuousMonoidHom eB)
      w (a : ProfiniteInteger)
    change eB (profinitePowerHom w (Multiplicative.ofAdd (a : ProfiniteInteger))) =
      profinitePowerHom (eB w) (Multiplicative.ofAdd (a : ProfiniteInteger)) at h
    exact h.trans (congrArg (fun x => profinitePowerHom x (Multiplicative.ofAdd
      (a : ProfiniteInteger))) hwB)
  have hJ : J.map e.toMulEquiv.toMonoidHom = J := by
    unfold J
    rw [Subgroup.map_topologicalClosure_eq_of_continuousMulEquiv e, MonoidHom.map_zpowers]
    change (Subgroup.zpowers (e w)).topologicalClosure = _
    rw [hw, closure_zpowers_profiniteUnitPower]
  exact ⟨e, hE, hJ⟩


private def rankTwoAbelianMatrix (v : TopologicalAbelianization P →ₜ* TopologicalAbelianization P) :
    Matrix (Fin 2) (Fin 2) ProfiniteInteger :=
  fun i j => profiniteRankTwoVector (c (v (TopologicalAbelianization.mk P (μ (ULift.up j))))) i

include hμ hc in
private theorem rankTwoAbelianMatrix_spec
    (v : TopologicalAbelianization P →ₜ* TopologicalAbelianization P)
    (x : TopologicalAbelianization P) :
    rankTwoAbelianMatrix (μ := μ) c v *ᵥ profiniteRankTwoVector (c x) =
      profiniteRankTwoVector (c (v x)) := by
  let p := TopologicalAbelianization.mkₜ P
  let f := ContinuousMonoidHom.toContinuousMonoidHom c
  let A := rankTwoAbelianMatrix (μ := μ) c v
  let g := (rankTwoMatrixAction A).comp (f.comp p)
  let k := f.comp (v.comp p)
  have he : g.toMonoidHom = k.toMonoidHom := by
    apply hμ.hom_ext ProC.hasOpenNormalBasisInClass_allFinite g.continuous k.continuous
    rintro ⟨j⟩
    apply rankTwoVector_injective
    change profiniteRankTwoVector (rankTwoMatrixAction A
      (c (TopologicalAbelianization.mk P (μ (ULift.up j))))) = _
    rw [rankTwoVector_matrixAction, hc, rankTwoVector_basis, Matrix.mulVec_single_one]
    rfl
  obtain ⟨y, rfl⟩ := TopologicalAbelianization.surjective_mk P x
  exact congrArg profiniteRankTwoVector (DFunLike.congr_fun he y)

include hμ hc in
private theorem isUnit_det_rankTwoAbelianMatrix
    (v : TopologicalAbelianization P ≃ₜ* TopologicalAbelianization P) :
    IsUnit (rankTwoAbelianMatrix (μ := μ) c (ContinuousMonoidHom.toContinuousMonoidHom v)).det := by
  let f := ContinuousMonoidHom.toContinuousMonoidHom v
  let g := ContinuousMonoidHom.toContinuousMonoidHom v.symm
  let A := rankTwoAbelianMatrix (μ := μ) c f
  let B := rankTwoAbelianMatrix (μ := μ) c g
  have hAB : A * B = 1 := by
    apply Matrix.ext
    intro i j
    let x := TopologicalAbelianization.mk P (μ (ULift.up j))
    have hx := (Matrix.mulVec_mulVec (profiniteRankTwoVector (c x)) A B).symm
    rw [show B = rankTwoAbelianMatrix (μ := μ) c g from rfl,
      rankTwoAbelianMatrix_spec hμ c hc g x, show A = rankTwoAbelianMatrix (μ := μ) c f from rfl,
      rankTwoAbelianMatrix_spec hμ c hc f (g x)] at hx
    have hfg : f (g x) = x := v.apply_symm_apply x
    have hbasis : profiniteRankTwoVector (c x) = Pi.single j 1 :=
      congrArg profiniteRankTwoVector (hc (ULift.up j)) |>.trans (rankTwoVector_basis j)
    rw [hfg, hbasis, Matrix.mulVec_single_one] at hx
    have hcol := congrFun hx i
    change (A * B) i j = _ at hcol
    rw [Matrix.one_apply]
    by_cases hij : i = j
    · subst i
      rw [ite_eq_left rfl]
      exact hcol.trans (Pi.single_eq_same _ _)
    · rw [ite_eq_right hij]
      exact hcol.trans (Pi.single_eq_of_ne hij _)
  exact IsUnit.of_mul_eq_one B.det (by rw [← Matrix.det_mul, hAB, Matrix.det_one])

include hμ hc in
/-- Every continuous abelian equivalence lifts to the actual metabelian
quotient while preserving the closed cyclic commutator subgroup. -/
theorem exists_freeProfinite_metabelianPeripheralLift_of_abelianEquiv
    (v : TopologicalAbelianization P ≃ₜ* TopologicalAbelianization P) :
    let q := continuousToMaxSolvQuot P 2
    let J := (Subgroup.zpowers ⁅q (μ (ULift.up 0)), q (μ (ULift.up 1))⁆).topologicalClosure
    ∃ e : MaxSolvQuot P 2 ≃ₜ* MaxSolvQuot P 2,
      metabelianInducedAbelianEquiv e = v ∧ J.map e.toMulEquiv.toMonoidHom = J := by
  intro q J
  let f := ContinuousMonoidHom.toContinuousMonoidHom v
  let A := rankTwoAbelianMatrix (μ := μ) c f
  obtain ⟨e, hA, hJ⟩ := exists_freeProfinite_metabelianRankTwoPeripheralMatrixLift hμ c hc A
    (isUnit_det_rankTwoAbelianMatrix hμ c hc v)
  refine ⟨e, ?_, hJ⟩
  apply ContinuousMulEquiv.ext
  intro x
  obtain ⟨y, rfl⟩ := metabelianAbelianProjection_surjective P x
  rw [metabelianInducedAbelianEquiv_projection]
  apply c.injective
  apply rankTwoVector_injective
  exact (hA y).trans (rankTwoAbelianMatrix_spec hμ c hc f (metabelianAbelianProjection P y))

end ProCGroups.FreeProC
