/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Completion.ProfinitePowers
public import Nyll.ProCGroups.FreeProC.Basic
public import Nyll.ProCGroups.Abelian.TopologicalAbelianization
public import Nyll.ProCGroups.ProC.Quotients.ClosedNormal
public import Mathlib.Algebra.BigOperators.Pi

/-! # Profinite integer coordinates of a finite free abelianization -/

public section

noncomputable section

namespace ProCGroups.FreeProC

open ProCGroups.ProC ProCGroups.Completion ProCGroups.Abelian

universe u

/-- The actual profinite integer coordinate vector for a chosen free generator. -/
@[expose] def profiniteBasisVector {I : Type u} (i : I) :
    I → ULift.{u} (Multiplicative ProfiniteInteger) := by
  classical
  exact Pi.mulSingle i (ULift.up (Multiplicative.ofAdd 1))

/-- Continuous homomorphisms from the finite coordinate product are determined
by the standard coordinate vectors. -/
theorem profiniteCoordinates_hom_ext {I : Type u} [Finite I]
    {A : Type u} [CommGroup A] [TopologicalSpace A] [T2Space A]
    (f g : (I → ULift.{u} (Multiplicative ProfiniteInteger)) →ₜ* A)
    (h : ∀ i, f (profiniteBasisVector i) = g (profiniteBasisVector i)) : f = g := by
  classical
  apply ContinuousMonoidHom.toMonoidHom_injective
  apply MonoidHom.functions_ext
  intro i a
  have heq : (fun z : ProfiniteInteger => f (Pi.mulSingle i (ULift.up (Multiplicative.ofAdd z)))) =
      (fun z : ProfiniteInteger => g (Pi.mulSingle i (ULift.up (Multiplicative.ofAdd z)))) := by
    apply denseRange_intToProCInteger_allFinite.equalizer
      (f.continuous.comp ((continuous_mulSingle i).comp
        (continuous_uliftUp.comp continuous_ofAdd)))
      (g.continuous.comp ((continuous_mulSingle i).comp
        (continuous_uliftUp.comp continuous_ofAdd)))
    funext n
    have hn : (ULift.up (Multiplicative.ofAdd (n : ProfiniteInteger)) :
        ULift.{u} (Multiplicative ProfiniteInteger)) =
          (ULift.up (Multiplicative.ofAdd (1 : ProfiniteInteger))) ^ n := by
      apply ULift.ext
      apply Multiplicative.ext
      change (n : ProfiniteInteger) = n • (1 : ProfiniteInteger)
      rw [zsmul_eq_mul, mul_one]
    change f (Pi.mulSingle i (ULift.up (Multiplicative.ofAdd (n : ProfiniteInteger)))) =
      g (Pi.mulSingle i (ULift.up (Multiplicative.ofAdd (n : ProfiniteInteger))))
    rw [hn, Pi.mulSingle_zpow, map_zpow, map_zpow]
    exact congrArg (fun x : A => x ^ n) (h i)
  exact congrFun heq a.down.toAdd

/-- A continuous linear combination of profinite integer coordinates in an
actual abelian profinite group, written multiplicatively. -/
def profiniteLinearCombination {I : Type u} [Fintype I]
    {A : Type u} [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]
    [CompactSpace A] [T2Space A] [TotallyDisconnectedSpace A] (v : I → A) :
    (I → ULift.{u} (Multiplicative ProfiniteInteger)) →ₜ* A where
  toFun a := ∏ i, profinitePowerHom (v i) (a i).down
  map_one' := by
    simp only [Pi.one_apply, ULift.one_down, map_one, Finset.prod_const_one]
  map_mul' a b := by
    simp only [Pi.mul_apply, ULift.mul_down, map_mul, Finset.prod_mul_distrib]
  continuous_toFun := continuous_finsetProd _ (fun i _ =>
    (profinitePowerHom (v i)).continuous.comp (continuous_uliftDown.comp (continuous_apply i)))

/-- A standard vector is sent to its designated group element. -/
theorem profiniteLinearCombination_basis {I : Type u} [Fintype I]
    {A : Type u} [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]
    [CompactSpace A] [T2Space A] [TotallyDisconnectedSpace A] (v : I → A) (i : I) :
    profiniteLinearCombination v (profiniteBasisVector i) = v i := by
  classical
  change (∏ j, profinitePowerHom (v j) ((Pi.mulSingle i
    (ULift.up (Multiplicative.ofAdd (1 : ProfiniteInteger))) :
      I → ULift.{u} (Multiplicative ProfiniteInteger)) j).down) = v i
  rw [Finset.prod_eq_single i]
  · rw [Pi.mulSingle_eq_same]
    exact profinitePowerHom_one (v i)
  · intro j _ hji
    rw [Pi.mulSingle_eq_of_ne hji, ULift.one_down, map_one]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

variable {P : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
  [CompactSpace P] [T2Space P] [TotallyDisconnectedSpace P]
variable {I : Type u} [TopologicalSpace I] [DiscreteTopology I] [Finite I] {μ : I → P}

/-- The actual topological abelianization of a finite-rank free profinite
group is the product of the completed integers on its specified basis. -/
theorem exists_freeProfiniteAbelianizationCoordinates
    (hμ : IsFreeProCGroup (C := (FiniteGroupClass.allFinite : FiniteGroupClass.{u})) μ) :
    ∃ e : TopologicalAbelianization P ≃ₜ* (I → ULift.{u} (Multiplicative ProfiniteInteger)),
      ∀ i, e (TopologicalAbelianization.mk P (μ i)) = profiniteBasisVector i := by
  classical
  let : Fintype I := Fintype.ofFinite I
  let : TotallyDisconnectedSpace (ULift.{u} (Multiplicative ProfiniteInteger)) :=
    Homeomorph.ulift.isEmbedding.isTotallyDisconnected_range.mp
      (isTotallyDisconnected_of_totallyDisconnectedSpace _)
  let : TotallyDisconnectedSpace (TopologicalAbelianization P) :=
    ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
      (Subgroup.closedCommutator P) (Subgroup.isClosed_closedCommutator P)
  let mk := TopologicalAbelianization.mkₜ P
  have hT : HasOpenNormalBasisInClass FiniteGroupClass.allFinite
      (I → ULift.{u} (Multiplicative ProfiniteInteger)) := hasOpenNormalBasisInClass_allFinite
  let f₀ := hμ.liftHom hT profiniteBasisVector continuous_of_discreteTopology
  let f := TopologicalAbelianization.lift f₀
  have hf (i : I) : f (mk (μ i)) = profiniteBasisVector i :=
    hμ.liftHom_apply hT profiniteBasisVector continuous_of_discreteTopology i
  let g := profiniteLinearCombination (fun i => mk (μ i))
  have hgf : g.comp f = ContinuousMonoidHom.id (TopologicalAbelianization P) := by
    apply TopologicalAbelianization.hom_ext
    have heq : (g.comp f).comp mk = mk := by
      apply Generation.continuousMonoidHom_ext_of_topologicallyGenerates hμ.generates_range
      rintro _ ⟨i, rfl⟩
      change g (f (mk (μ i))) = mk (μ i)
      rw [hf i]
      exact profiniteLinearCombination_basis _ i
    intro x
    exact DFunLike.congr_fun heq x
  have hfg : f.comp g = ContinuousMonoidHom.id
      (I → ULift.{u} (Multiplicative ProfiniteInteger)) := by
    apply profiniteCoordinates_hom_ext
    intro i
    change f (profiniteLinearCombination (fun i => mk (μ i)) (profiniteBasisVector i)) = _
    rw [profiniteLinearCombination_basis]
    exact hf i
  let e := ContinuousMulEquiv.ofHomInv f g
    (fun a => DFunLike.congr_fun hgf a) (fun a => DFunLike.congr_fun hfg a)
  exact ⟨e, hf⟩

end ProCGroups.FreeProC
