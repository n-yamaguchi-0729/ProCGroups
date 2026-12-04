/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.SigmaMixedFiniteDescent
public import Nyll.ProCGroups.Abelian.MaximalAbelianProSigma
public import Nyll.ProCGroups.Topologies.Conjugation

/-!
# Lifting finite abelian-by-abelian quotients

Once the original abelian quotient lifts, the comparison on the
abelian pro-Sigma quotient of its kernel lifts the second
stage. The kernel of that lift on the first-stage subgroup is invariant
under conjugation by the entire group. The resulting finite quotient
retains the given abelian quotient and agrees with the original map.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.Abelian.MixedAbelianProSigma

open ProC
open scoped IsMulCommutative

universe u

/-- Restrict the fibre map to the inverse image of the fixed abelian quotient. -/
def relativeFirstStageMap
    {B T Q : Type u} [Group B] [TopologicalSpace B] [Group T] [TopologicalSpace T]
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    (s : B →ₜ* T) (q : B →ₜ* Q) (a : T →ₜ* TopologicalAbelianization Q)
    (h : a.comp s = (TopologicalAbelianization.mkₜ Q).comp q) :
    finiteFirstStage q →ₜ* a.toMonoidHom.ker where
  toFun b := ⟨s (b : B), by
    have hb : q (b : B) ∈ Subgroup.closedCommutator Q := b.property
    have hev : a (s (b : B)) = TopologicalAbelianization.mkₜ Q (q (b : B)) :=
      DFunLike.congr_fun h (b : B)
    exact hev.trans (TopologicalAbelianization.mk_eq_one_iff.mpr hb)⟩
  map_one' := Subtype.ext (map_one s)
  map_mul' b c := Subtype.ext (map_mul s (b : B) (c : B))
  continuous_toFun := (s.continuous_toFun.comp continuous_subtype_val).subtype_mk _

variable {B T Q : Type u}
  [Group B] [TopologicalSpace B] [IsTopologicalGroup B] [CompactSpace B]
  [Group T] [TopologicalSpace T] [IsTopologicalGroup T]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [Finite Q] [DiscreteTopology Q]
  [IsMulCommutative (Subgroup.closedCommutator Q)]

local notation "Q'" => Subgroup.closedCommutator Q
local notation "Qab" => TopologicalAbelianization Q
local notation "ab" => TopologicalAbelianization.mkₜ Q

variable (s : B →ₜ* T) (q : B →ₜ* Q)
variable (a : T →ₜ* TopologicalAbelianization Q)
variable (ha : a.comp s = (TopologicalAbelianization.mkₜ Q).comp q)

variable (sigma : Set ℕ) (hq : Function.Surjective q)
variable (hQ : FiniteGroupClass.sigmaGroup sigma (Subgroup.closedCommutator Q))

local notation "S" => finiteFirstStage q
local notation "D" => a.toMonoidHom.ker
local notation "sD" => relativeFirstStageMap s q a ha
local notation "qD" => finiteFirstStageMap q

include hQ in
private theorem relativeFirstStage_comp_injective [CompactSpace T]
    (hs : Function.Surjective (AbelianProSigmaQuotient.map sigma sD))
    {f g : D →ₜ* Q'} (hfg : ∀ b : S, f (sD b) = g (sD b)) :
    f = g := by
  have : CompactSpace D :=
    (ContinuousMonoidHom.isClosed_ker a).isClosedEmbedding_subtypeVal.compactSpace
  have hQbasis := HasOpenNormalBasisInClass.of_finite_discrete
    (FiniteGroupClass.sigmaGroup_quotientClosed sigma) hQ
  apply ContinuousMonoidHom.ext
  intro z
  obtain ⟨v, hv⟩ := hs (AbelianProSigmaQuotient.mk sigma D z)
  obtain ⟨b, rfl⟩ := AbelianProSigmaQuotient.surjective_mk sigma S v
  have hmk : AbelianProSigmaQuotient.mk sigma D (sD b) =
      AbelianProSigmaQuotient.mk sigma D z := hv
  calc
    f z = AbelianProSigmaQuotient.lift sigma f hQbasis
        (AbelianProSigmaQuotient.mk sigma D z) := rfl
    _ = f (sD b) := by rw [← hmk, AbelianProSigmaQuotient.lift_apply_mk]
    _ = g (sD b) := hfg b
    _ = g z := by
      change AbelianProSigmaQuotient.lift sigma g hQbasis
          (AbelianProSigmaQuotient.mk sigma D (sD b)) = g z
      rw [hmk, AbelianProSigmaQuotient.lift_apply_mk]

omit [IsTopologicalGroup B] [CompactSpace B] [IsTopologicalGroup T]
  [Finite Q] [DiscreteTopology Q] [IsMulCommutative (Subgroup.closedCommutator Q)] in
include hq ha in
private theorem relativeFirstStage_ab_surjective : Function.Surjective (a.comp s) := by
  intro z
  obtain ⟨v, rfl⟩ := TopologicalAbelianization.surjective_mk Q z
  obtain ⟨b, rfl⟩ := hq v
  exact ⟨b, DFunLike.congr_fun ha b⟩

omit [IsTopologicalGroup B] [CompactSpace B] [Finite Q] [DiscreteTopology Q]
  [IsMulCommutative (Subgroup.closedCommutator Q)] in
include hq in
private theorem relativeFirstStageMap_firstStage_surjective : Function.Surjective qD := by
  intro z
  obtain ⟨b, hb⟩ := hq (z : Q)
  exact ⟨⟨b, show q b ∈ Q' by rw [hb]; exact z.property⟩, Subtype.ext hb⟩

omit [IsTopologicalGroup B] [CompactSpace B] [IsTopologicalGroup T]
  [Finite Q] [DiscreteTopology Q] [IsMulCommutative (Subgroup.closedCommutator Q)] in
include hq ha in
private theorem relativeFirstStage_subgroupDecomposition (t : T) :
    ∃ (z : D) (b : B), t = (z : T) * s b := by
  obtain ⟨b, hb⟩ := relativeFirstStage_ab_surjective s q a ha hq (a t)
  have hz : t * (s b)⁻¹ ∈ D := by
    change a (t * (s b)⁻¹) = 1
    rw [map_mul, map_inv, show a (s b) = a t from hb, mul_inv_cancel]
  refine ⟨⟨t * (s b)⁻¹, hz⟩, b, ?_⟩
  exact (inv_mul_cancel_right _ _).symm

include hq hQ in
private theorem relativeFirstStage_kerMap_normal [CompactSpace T]
    (hs : Function.Surjective (AbelianProSigmaQuotient.map sigma sD))
    (d : D →ₜ* Q') (hd : ∀ b : S, d (sD b) = qD b) :
    (d.toMonoidHom.ker.map (D).subtype).Normal := by
  let c (b : B) := Subgroup.conjNormalContinuousMulEquiv D (s b)
  let cQ (b : B) := Subgroup.conjNormalContinuousMulEquiv Q' (q b)
  have : (S).Normal := Subgroup.Normal.comap inferInstance _
  have hconj (b : B) (z : D) : d (c b z) = cQ b (d z) := by
    have h : d.comp (ContinuousMonoidHom.toContinuousMonoidHom (c b)) =
        (ContinuousMonoidHom.toContinuousMonoidHom (cQ b)).comp d := by
      apply relativeFirstStage_comp_injective s q a ha sigma hQ hs
      intro w
      let cw := Subgroup.conjNormalContinuousMulEquiv S b w
      have h₁ : c b (sD w) = sD cw := by
        apply Subtype.ext
        change s b * s (w : B) * (s b)⁻¹ = s (b * (w : B) * b⁻¹)
        rw [map_mul, map_mul, map_inv]
      have h₂ : qD cw = cQ b (qD w) := by
        apply Subtype.ext
        change q (b * (w : B) * b⁻¹) = q b * q (w : B) * (q b)⁻¹
        rw [map_mul, map_mul, map_inv]
      change d (c b (sD w)) = cQ b (d (sD w))
      rw [h₁, hd cw, hd w, h₂]
    exact DFunLike.congr_fun h z
  constructor
  rintro x ⟨y, hy, rfl⟩ t
  obtain ⟨z, b, rfl⟩ := relativeFirstStage_subgroupDecomposition s q a ha hq t
  refine ⟨z * c b y * z⁻¹, ?_, ?_⟩
  · change d (z * c b y * z⁻¹) = 1
    rw [map_mul, map_mul, hconj b y, show d y = 1 from hy, map_one, mul_one,
      map_inv, mul_inv_cancel]
  · change (z : T) * (s b * (y : T) * (s b)⁻¹) * (z : T)⁻¹ =
      ((z : T) * s b) * (y : T) * ((z : T) * s b)⁻¹
    group

include hq hQ in
/-- Once the abelian stage lifts, the pro-Sigma comparison on its kernel
lifts the original finite mixed quotient uniquely, preserving that stage. -/
theorem existsUnique_finiteMixedLift_of_firstStageComparison
    [CompactSpace T]
    (hs : Function.Bijective (AbelianProSigmaQuotient.map sigma sD)) :
    ∃! r : T →ₜ* Q, r.comp s = q ∧ (ab).comp r = a := by
  let f := AbelianProSigmaQuotient.map sigma sD
  let e := ContinuousMulEquiv.ofBijectiveCompactToT2
    f.toMonoidHom f.continuous_toFun hs
  let d : D →ₜ* Q' := (finiteFirstStageLift sigma q hQ).comp
    ((ContinuousMonoidHom.toContinuousMonoidHom e.symm).comp
      (AbelianProSigmaQuotient.mk sigma D))
  have hd (b : S) : d (sD b) = qD b := by
    change finiteFirstStageLift sigma q hQ
      (e.symm (e (AbelianProSigmaQuotient.mk sigma S b))) = _
    rw [e.symm_apply_apply]
    exact finiteFirstStageLift_apply_mk sigma q hQ b
  let N := d.toMonoidHom.ker.map (D).subtype
  have : N.Normal := relativeFirstStage_kerMap_normal s q a ha sigma hq hQ hs.2 d hd
  have hN : IsClosed (N : Set T) :=
    (ContinuousMonoidHom.isClosed_ker a).isClosedMap_subtype_val _
      (ContinuousMonoidHom.isClosed_ker d)
  let π : T →ₜ* T ⧸ N := ⟨QuotientGroup.mk' N, QuotientGroup.continuous_mk⟩
  let g := π.comp s
  have hg : Function.Surjective g := by
    intro ξ
    obtain ⟨t, rfl⟩ := QuotientGroup.mk'_surjective N ξ
    obtain ⟨z, b, rfl⟩ := relativeFirstStage_subgroupDecomposition s q a ha hq t
    obtain ⟨w, hw⟩ := relativeFirstStageMap_firstStage_surjective q hq (d z)
    have hn : (z : T) * (s (w : B))⁻¹ ∈ N := by
      refine ⟨z * (sD w)⁻¹, ?_, rfl⟩
      change d (z * (sD w)⁻¹) = 1
      rw [map_mul, map_inv, hd w, hw, mul_inv_cancel]
    have hp : π (z : T) = π (s (w : B)) := by
      have hz : π ((z : T) * (s (w : B))⁻¹) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr hn
      rw [map_mul, map_inv] at hz
      exact eq_of_mul_inv_eq_one hz
    refine ⟨(w : B) * b, ?_⟩
    change π (s ((w : B) * b)) = π ((z : T) * s b)
    rw [map_mul s, map_mul π, map_mul π, hp]
  have hk : g.toMonoidHom.ker ≤ q.toMonoidHom.ker := by
    intro b hb
    have h : s b ∈ N := (QuotientGroup.eq_one_iff _).mp hb
    obtain ⟨z, hz, hzb⟩ := h
    have hb' : q b ∈ Q' := TopologicalAbelianization.mk_eq_one_iff.mp (by
      change ab (q b) = 1
      rw [← show a (s b) = ab (q b) from DFunLike.congr_fun ha b, ← hzb]
      exact z.property)
    let w : S := ⟨b, hb'⟩
    have hzw : sD w = z := Subtype.ext hzb.symm
    have hw : qD w = 1 := (hd w).symm.trans (hzw ▸ hz)
    exact congrArg Subtype.val hw
  let rAlg := g.toMonoidHom.liftOfSurjective hg ⟨q.toMonoidHom, hk⟩
  have hrAlg (b : B) : rAlg (g b) = q b :=
    MonoidHom.liftOfRightInverse_comp_apply
      (f := g.toMonoidHom) (f_inv := Function.surjInv hg)
      (Function.rightInverse_surjInv hg) ⟨q.toMonoidHom, hk⟩ b
  have hrCont : Continuous rAlg := by
    apply (Topology.IsQuotientMap.of_surjective_continuous
      hg g.continuous_toFun).continuous_iff.mpr
    convert q.continuous_toFun using 1
    funext b
    exact hrAlg b
  let r : T →ₜ* Q := (⟨rAlg, hrCont⟩ : (T ⧸ N) →ₜ* Q).comp π
  have hr : r.comp s = q := ContinuousMonoidHom.ext hrAlg
  have hra : (ab).comp r = a := by
    apply ContinuousMonoidHom.ext
    intro t
    obtain ⟨b, hb⟩ := hg (π t)
    change π (s b) = π t at hb
    have haN : N ≤ D := by
      rintro _ ⟨w, _, rfl⟩
      exact w.property
    let a' := QuotientGroup.liftₜ N a haN
    have hπ : a (s b) = a t := congrArg a' hb
    change ab (r t) = a t
    have hrt : r t = q b := (congrArg rAlg hb).symm.trans (hrAlg b)
    rw [hrt, ← show a (s b) = ab (q b) from DFunLike.congr_fun ha b, hπ]
  refine ⟨r, ⟨hr, hra⟩, ?_⟩
  intro r' hr'
  let restrict (k : T →ₜ* Q) (hk : (ab).comp k = a) : D →ₜ* Q' :=
    { toFun := fun z => ⟨k z, TopologicalAbelianization.mk_eq_one_iff.mp
        ((DFunLike.congr_fun hk (z : T)).trans z.property)⟩
      map_one' := Subtype.ext (map_one k)
      map_mul' z w := Subtype.ext (map_mul k (z : T) (w : T))
      continuous_toFun := (k.continuous_toFun.comp continuous_subtype_val).subtype_mk _ }
  have hrD : restrict r' hr'.2 = restrict r hra := by
    apply relativeFirstStage_comp_injective s q a ha sigma hQ hs.2
    intro b
    apply Subtype.ext
    exact (DFunLike.congr_fun hr'.1 (b : B)).trans (hrAlg b).symm
  apply ContinuousMonoidHom.ext
  intro t
  obtain ⟨z, b, rfl⟩ := relativeFirstStage_subgroupDecomposition s q a ha hq t
  have hz : r' z = r z := congrArg Subtype.val (DFunLike.congr_fun hrD z)
  have hb : r' (s b) = r (s b) :=
    (DFunLike.congr_fun hr'.1 b).trans (DFunLike.congr_fun hr b).symm
  rw [map_mul, map_mul, hz, hb]

end ProCGroups.Abelian.MixedAbelianProSigma
