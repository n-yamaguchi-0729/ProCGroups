/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.ProfiniteCommutatorPowerCorrection
public import Nyll.ProCGroups.Abelian.TwoGeneratorMetabelianSurjectivity
public import Nyll.ProCGroups.FreeProC.ProfiniteBasisPowers
public import Nyll.ProCGroups.FiniteStepSolvableQuotients.Commutators.Basic
public import Nyll.ProCGroups.FiniteStepSolvableQuotients.SlimnessAndTorsion
public import Nyll.ProCGroups.ProC.Quotients.ClosedNormal

/-! # Commutator-preserving determinant lifts on the actual metabelian quotient -/

public section

noncomputable section

namespace ProCGroups.FreeProC

open ProCGroups.Completion ProCGroups.Abelian ProCGroups.Generation ProCGroups.ProC
open ProCGroups.FiniteStepSolvableQuotients ProCGroups.FiniteGeneration
open scoped commutatorElement

universe u

variable {P : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
  [CompactSpace P] [T2Space P] [TotallyDisconnectedSpace P]
variable {μ : ULift.{u} (Fin 2) → P}

/-- The images of the two free generators generate the actual metabelian quotient. -/
theorem topologicallyGenerates_metabelianPair
    (hμ : IsFreeProCGroup (C := (FiniteGroupClass.allFinite : FiniteGroupClass.{u})) μ) :
    let q := continuousToMaxSolvQuot P 2
    TopologicallyGenerates ({q (μ (ULift.up 0)), q (μ (ULift.up 1))} : Set (MaxSolvQuot P 2)) := by
  intro q
  have h := topologicallyGenerates_image_of_continuousSurjective q.toMonoidHom q.continuous
    (continuousToMaxSolvQuot_surjective P 2) hμ.generates_range
  have heq : q '' Set.range μ = {q (μ (ULift.up 0)), q (μ (ULift.up 1))} := by
    ext z
    constructor
    · rintro ⟨_, ⟨⟨i⟩, rfl⟩, rfl⟩
      fin_cases i
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
    · intro hz
      rcases Set.mem_insert_iff.mp hz with rfl | hz
      · exact ⟨_, ⟨ULift.up 0, rfl⟩, rfl⟩
      · rw [Set.mem_singleton_iff.mp hz]
        exact ⟨_, ⟨ULift.up 1, rfl⟩, rfl⟩
  exact heq ▸ h

omit [T2Space P] [TotallyDisconnectedSpace P] in
private theorem closedCommutator_isMulCommutative_metabelian :
    IsMulCommutative (Subgroup.closedCommutator (MaxSolvQuot P 2)) := by
  apply Subgroup.commutator_self_eq_bot_iff.mp
  have h := topDerivedTop_eq_bot_maxSolvQuot (G := P) 2
  change (⁅Subgroup.closedCommutator (MaxSolvQuot P 2),
    Subgroup.closedCommutator (MaxSolvQuot P 2)⁆).topologicalClosure = ⊥ at h
  apply bot_unique
  exact h ▸ Subgroup.le_topologicalClosure _

/-- A diagonal unit substitution on the first abelianized generator has a
metabelian lift fixing the second abelianized generator and taking the actual
commutator to the corresponding profinite unit power. -/
theorem exists_freeProfinite_metabelianUnitPowerCommutatorLift
    (hμ : IsFreeProCGroup (C := (FiniteGroupClass.allFinite : FiniteGroupClass.{u})) μ)
    (a : ProfiniteIntegerˣ) :
    let q := continuousToMaxSolvQuot P 2
    let : TotallyDisconnectedSpace (MaxSolvQuot P 2) :=
      ProCGroups.totallyDisconnectedSpace_quotient_closedNormal (topDerivedTop P 2) inferInstance
    let x := q (μ (ULift.up 0))
    let y := q (μ (ULift.up 1))
    let w := profinitePowerHom ⁅x, y⁆ (Multiplicative.ofAdd (a : ProfiniteInteger))
    ∃ (e : MaxSolvQuot P 2 ≃ₜ* MaxSolvQuot P 2)
      (d : Subgroup.closedCommutator (MaxSolvQuot P 2)),
      e x = profinitePowerHom x (Multiplicative.ofAdd (a : ProfiniteInteger)) ∧
      e y = y * d.val ∧ e ⁅x, y⁆ = w := by
  intro q hM x y w
  let M := MaxSolvQuot P 2
  have : IsMulCommutative (Subgroup.closedCommutator M) :=
    closedCommutator_isMulCommutative_metabelian (P := P)
  let x' := profinitePowerHom x (Multiplicative.ofAdd (a : ProfiniteInteger))
  obtain ⟨d, hcomm⟩ := exists_commutator_profiniteUnitPower_correction x y a
  let v (i : ULift.{u} (Fin 2)) := if i.down = 0 then x' else y * d.val
  let g : P →ₜ* M := hμ.liftHom hasOpenNormalBasisInClass_allFinite v continuous_of_discreteTopology
  have hgen (i : ULift.{u} (Fin 2)) : g (μ i) = v i :=
    hμ.liftHom_apply hasOpenNormalBasisInClass_allFinite v continuous_of_discreteTopology i
  have hker : topDerivedTop P 2 ≤ g.toMonoidHom.ker := by
    intro r hr
    have h := (topDerivedTop_le_comap g 2) hr
    change g r ∈ topDerivedTop M 2 at h
    rw [topDerivedTop_eq_bot_maxSolvQuot (G := P) 2] at h
    exact h
  let f : M →ₜ* M := ProCGroups.QuotientGroup.liftₜ (topDerivedTop P 2) g hker
  have hfx : f x = x' := hgen (ULift.up 0)
  have hfy : f y = y * d.val := hgen (ULift.up 1)
  have hfcomm : f ⁅x, y⁆ = w := by rw [map_commutatorElement f, hfx, hfy]; exact hcomm
  let ab := TopologicalAbelianization.mkₜ M
  let : TotallyDisconnectedSpace (TopologicalAbelianization M) :=
    ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
      (Subgroup.closedCommutator M) (Subgroup.isClosed_closedCommutator M)
  let b (i : ULift.{u} (Fin 2)) : ProfiniteIntegerˣ := if i.down = 0 then a else 1
  obtain ⟨e₀, he₀⟩ := exists_freeProfinite_metabelianBasisPowerEquiv hμ b
  have hp : (ab.comp g).toMonoidHom =
      ((ab.comp (ContinuousMonoidHom.toContinuousMonoidHom e₀)).comp q).toMonoidHom := by
    apply hμ.hom_ext hasOpenNormalBasisInClass_allFinite (ab.comp g).continuous
      ((ab.comp (ContinuousMonoidHom.toContinuousMonoidHom e₀)).comp q).continuous
    intro i
    change ab (g (μ i)) = ab (e₀ (q (μ i)))
    rw [hgen i]
    have he := he₀ i
    change e₀ (q (μ i)) = q (profinitePowerHom (μ i) (Multiplicative.ofAdd (b i :
      ProfiniteInteger))) at he
    rw [he, map_profinitePowerHom q]
    rcases i with ⟨i⟩
    fin_cases i
    · rfl
    · have hd : ab d.val = 1 := by
        change d.val ∈ ab.toMonoidHom.ker
        rw [TopologicalAbelianization.ker_mk]
        exact d.property
      change ab (y * d.val) = ab (profinitePowerHom y (Multiplicative.ofAdd (1 : ProfiniteInteger)))
      rw [map_mul, hd, mul_one, profinitePowerHom_one]
  have ha : Function.Surjective (ab.comp f) := by
    intro z
    obtain ⟨m, rfl⟩ := TopologicalAbelianization.surjective_mk M z
    obtain ⟨r, hr⟩ := continuousToMaxSolvQuot_surjective P 2 (e₀.symm m)
    refine ⟨q r, ?_⟩
    change ab (g r) = ab m
    have h := DFunLike.congr_fun hp r
    change ab (g r) = ab (e₀ (q r)) at h
    exact h.trans (congrArg ab ((congrArg e₀ hr).trans (e₀.apply_symm_apply m)))
  have hcontains : ⁅x, y⁆ ∈ f.toMonoidHom.range := by
    refine ⟨profinitePowerHom ⁅x, y⁆ (Multiplicative.ofAdd (↑a⁻¹ : ProfiniteInteger)), ?_⟩
    change f (profinitePowerHom ⁅x, y⁆ (Multiplicative.ofAdd (↑a⁻¹ : ProfiniteInteger))) = _
    rw [map_profinitePowerHom, hfcomm]
    change profinitePowerHom (profinitePowerHom ⁅x, y⁆ (Multiplicative.ofAdd (a :
      ProfiniteInteger))) (Multiplicative.ofAdd (↑a⁻¹ : ProfiniteInteger)) = _
    rw [profinitePowerHom_mul, Units.mul_inv, profinitePowerHom_one]
  have hpair : TopologicallyGenerates ({x, y} : Set M) := topologicallyGenerates_metabelianPair hμ
  have hsurj : Function.Surjective f :=
    surjective_of_commutator_mem_range_of_generatingPair f x y hpair hcontains ha
  let : DecidableEq M := Classical.decEq M
  have hfin : TopologicallyFinitelyGenerated M := by
    refine ⟨{x, y}, ?_⟩
    simpa only [Finset.coe_insert, Finset.coe_singleton] using hpair
  obtain ⟨e, he⟩ := surjContinuousEndomorphismsAreAutomorphisms_of_topologicallyFinitelyGenerated
    hfin f hsurj
  exact ⟨e, d, (he x).trans hfx, (he y).trans hfy, (he ⁅x, y⁆).trans hfcomm⟩

end ProCGroups.FreeProC
