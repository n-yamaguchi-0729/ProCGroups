/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Topologies.ProfiniteContinuousAutomorphisms
public import Nyll.ProCGroups.Topologies.ArithmeticInnerCorrectionFiberTransport
public import Nyll.ProCGroups.FiniteGeneration.CharacteristicChainsAndIndices
public import Nyll.ProCGroups.ProC.Quotients.ClosedNormal

/-! # Profinite topology of continuous automorphisms in finite rank -/

public section

noncomputable section

open Set Topology
open scoped Topology

namespace ProCGroups.ContinuousAut

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

local notation "I" => CharacteristicOpenNormal G
local notation "Q[" N "]" => characteristicQuotient G N

local instance discreteAutomorphismTopology (J : Type*) [Group J] :
    TopologicalSpace (MulAut J) := ⊥

local instance discreteAutomorphismTopology_discrete (J : Type*) [Group J] :
    DiscreteTopology (MulAut J) := ⟨rfl⟩

local instance discreteCharacteristicQuotient (N : I) : DiscreteTopology (Q[N]) :=
  QuotientGroup.discreteTopology N.val.isOpen

local instance finiteCharacteristicAutomorphisms [CompactSpace G] (N : I) :
    Finite (MulAut (Q[N])) := by
  let : Finite (Q[N]) := openNormalSubgroup_finiteQuotient N.val
  exact Finite.of_injective (fun e : MulAut (Q[N]) => (e : Q[N] → Q[N]))
    DFunLike.coe_injective

private abbrev quotientPoint (N : I) : G →* Q[N] := QuotientGroup.mk' N.val.toSubgroup

private abbrev pointCoordinates (x : G) : ∀ N : I, Q[N] := fun N => quotientPoint N x

private theorem coordinate_apply_point (a : ContinuousAut G) (N : I) (x : G) :
    characteristicCoordinates G a N (quotientPoint N x) = quotientPoint N (a.val x) := rfl

variable [CompactSpace G] [TotallyDisconnectedSpace G]

/-- Finite characteristic quotients separate elements of a finitely
generated profinite group. -/
private theorem pointCoordinates_injective
    (hG : FiniteGeneration.TopologicallyFinitelyGenerated G) :
    Function.Injective (pointCoordinates (G := G)) := by
  intro x y h
  by_contra hxy
  obtain ⟨V, _, _, hopen, hchar, hcofinal⟩ :=
    FiniteGeneration.exists_characteristicOpenBasis_of_topologicallyFinitelyGenerated hG
  let U := ({x / y} : Set G)ᶜ
  have h1 : (1 : G) ∈ U := fun he =>
    hxy (div_eq_one.mp (Set.mem_singleton_iff.mp he).symm)
  obtain ⟨n, hn⟩ := hcofinal U (isClosed_singleton.isOpen_compl.mem_nhds h1)
  have hnormal : (V n).Normal :=
    ⟨fun x hx y => (hchar n (specifiedInnerContinuousMulEquiv y) x).mpr hx⟩
  let N : I := ⟨⟨⟨V n, hopen n⟩, hnormal⟩, ⟨fun e => Subgroup.ext (hchar n e)⟩⟩
  have hnxy : x / y ∈ N.val.toSubgroup :=
    QuotientGroup.eq_iff_div_mem.mp (congrFun h N)
  exact (hn hnxy) (Set.mem_singleton _)

private theorem pointCoordinates_isClosedEmbedding
    (hG : FiniteGeneration.TopologicallyFinitelyGenerated G) :
    IsClosedEmbedding (pointCoordinates (G := G)) :=
  (continuous_pi fun N => QuotientGroup.continuous_mk (N := N.val.toSubgroup)).isClosedEmbedding
    (pointCoordinates_injective hG)

/-- Reduction on the finite characteristic quotients is a topological
embedding of the full continuous automorphism group. -/
theorem characteristicCoordinates_isEmbedding
    (hG : FiniteGeneration.TopologicallyFinitelyGenerated G) :
    IsEmbedding (characteristicCoordinates G) := by
  refine ⟨⟨rfl⟩, ?_⟩
  intro a b hab
  apply Subtype.ext
  apply MulEquiv.ext
  intro x
  apply pointCoordinates_injective hG
  funext N
  exact (coordinate_apply_point a N x).symm.trans
    ((congrArg (fun F : MulAut (Q[N]) => F (quotientPoint N x)) (congrFun hab N)).trans
      (coordinate_apply_point b N x))

/-- The actual finite-quotient topology is Hausdorff in finite rank. -/
theorem t2Space_of_topologicallyFinitelyGenerated
    (hG : FiniteGeneration.TopologicallyFinitelyGenerated G) :
    T2Space (ContinuousAut G) :=
  (characteristicCoordinates_isEmbedding hG).t2Space

/-- The actual finite-quotient topology is totally disconnected in finite rank. -/
theorem totallyDisconnectedSpace_of_topologicallyFinitelyGenerated
    (hG : FiniteGeneration.TopologicallyFinitelyGenerated G) :
    TotallyDisconnectedSpace (ContinuousAut G) :=
  (characteristicCoordinates_isEmbedding hG).isTotallyDisconnected_range.mp
    (fun _ _ ht => ht.subsingleton)

omit [CompactSpace G] [TotallyDisconnectedSpace G] in
private theorem exists_matches_finite_of_mem_closure
    (b : ∀ N : I, MulAut (Q[N]))
    (hb : b ∈ closure (range (characteristicCoordinates G))) (S : Finset I) :
    ∃ a : ContinuousAut G, ∀ N ∈ S, characteristicCoordinates G a N = b N := by
  let U := (↑S : Set I).pi fun N => {b N}
  have hU : IsOpen U := isOpen_set_pi S.finite_toSet fun N _ => isOpen_discrete {b N}
  have hbU : b ∈ U := fun N _ => Set.mem_singleton _
  obtain ⟨_, hx, ⟨a, rfl⟩⟩ := mem_closure_iff_nhds.mp hb U (hU.mem_nhds hbU)
  exact ⟨a, fun N hN => Set.mem_singleton_iff.mp (hx N hN)⟩

omit [TotallyDisconnectedSpace G] in
private theorem exists_realized_point_of_finite
    (b : ∀ N : I, Q[N]) (hb : ∀ S : Finset I, ∃ x : G, ∀ N ∈ S, quotientPoint N x = b N) :
    ∃ x : G, pointCoordinates x = b := by
  let K (N : I) := (quotientPoint N) ⁻¹' {b N}
  have hclosed (N : I) : IsClosed (K N) :=
    isClosed_singleton.preimage (QuotientGroup.continuous_mk (N := N.val.toSubgroup))
  have hfinite (S : Finset I) : (⋂ N ∈ S, K N).Nonempty := by
    obtain ⟨x, hx⟩ := hb S
    refine ⟨x, Set.mem_iInter₂.mpr fun N hN => ?_⟩
    exact Set.mem_singleton_iff.mpr (hx N hN)
  obtain ⟨x, hx⟩ := CompactSpace.iInter_nonempty hclosed hfinite
  exact ⟨x, funext fun N => Set.mem_singleton_iff.mp (Set.mem_iInter.mp hx N)⟩

/-- The image in the product of the finite characteristic automorphism
groups is closed. Finite matching recovers the values of the map and its
inverse in the original compact group. -/
theorem isClosed_range_characteristicCoordinates
    (hG : FiniteGeneration.TopologicallyFinitelyGenerated G) :
    IsClosed (range (characteristicCoordinates G)) := by
  classical
  apply isClosed_of_closure_subset
  intro b hb
  have hforward (x : G) : ∃ y : G, ∀ N : I, quotientPoint N y = b N (quotientPoint N x) := by
    obtain ⟨y, hy⟩ := exists_realized_point_of_finite (fun N => b N (quotientPoint N x)) (by
      intro S
      obtain ⟨a, ha⟩ := exists_matches_finite_of_mem_closure b hb S
      exact ⟨a.val x, fun N hN => (coordinate_apply_point a N x).symm.trans
        (congrArg (fun F : MulAut (Q[N]) => F (quotientPoint N x)) (ha N hN))⟩)
    exact ⟨y, fun N => congrFun hy N⟩
  have hbackward (x : G) :
      ∃ y : G, ∀ N : I, quotientPoint N y = (b N).symm (quotientPoint N x) := by
    obtain ⟨y, hy⟩ := exists_realized_point_of_finite
      (fun N => (b N).symm (quotientPoint N x)) (by
      intro S
      obtain ⟨a, ha⟩ := exists_matches_finite_of_mem_closure b hb S
      refine ⟨a.val.symm x, fun N hN => ?_⟩
      apply (b N).injective
      rw [MulEquiv.apply_symm_apply, ← ha N hN, coordinate_apply_point,
        MulEquiv.apply_symm_apply])
    exact ⟨y, fun N => congrFun hy N⟩
  choose f hf using hforward
  choose g hg using hbackward
  let a : G ≃* G :=
    { toFun := f
      invFun := g
      left_inv := fun x => pointCoordinates_injective hG (funext fun N => by
        change quotientPoint N (g (f x)) = quotientPoint N x
        rw [hg, hf, MulEquiv.symm_apply_apply])
      right_inv := fun x => pointCoordinates_injective hG (funext fun N => by
        change quotientPoint N (f (g x)) = quotientPoint N x
        rw [hf, hg, MulEquiv.apply_symm_apply])
      map_mul' := fun x y => pointCoordinates_injective hG (funext fun N => by
        change quotientPoint N (f (x * y)) = quotientPoint N (f x * f y)
        rw [hf (x * y) N, map_mul (quotientPoint N) x y, map_mul (b N),
          map_mul (quotientPoint N) (f x) (f y), hf x N, hf y N]) }
  have hfcont : Continuous f := by
    apply (pointCoordinates_isClosedEmbedding hG).isEmbedding.continuous_iff.mpr
    apply continuous_pi
    intro N
    exact (continuous_of_discreteTopology (f := b N)).comp
      (QuotientGroup.continuous_mk (N := N.val.toSubgroup)) |>.congr
        (fun x => (hf x N).symm)
  have hgcont : Continuous g := by
    apply (pointCoordinates_isClosedEmbedding hG).isEmbedding.continuous_iff.mpr
    apply continuous_pi
    intro N
    exact (continuous_of_discreteTopology (f := (b N).symm)).comp
      (QuotientGroup.continuous_mk (N := N.val.toSubgroup)) |>.congr
        (fun x => (hg x N).symm)
  refine ⟨⟨a, hfcont, hgcont⟩, ?_⟩
  funext N
  apply MulEquiv.ext
  intro z
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N.val.toSubgroup z
  exact (coordinate_apply_point ⟨a, hfcont, hgcont⟩ N x).trans (hf x N)

/-- The actual automorphism group is compact for the finite-quotient topology. -/
theorem compactSpace_of_topologicallyFinitelyGenerated
    (hG : FiniteGeneration.TopologicallyFinitelyGenerated G) :
    CompactSpace (ContinuousAut G) :=
  (IsClosedEmbedding.mk (characteristicCoordinates_isEmbedding hG)
    (isClosed_range_characteristicCoordinates hG)).compactSpace

omit [CompactSpace G] [TotallyDisconnectedSpace G] in
private theorem continuous_innerAutomorphism :
    Continuous (fun x : G => ofContinuousMulEquiv (specifiedInnerContinuousMulEquiv x)) := by
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro N
  let c : Q[N] → MulAut (Q[N]) := MulAut.conj
  have he (x : G) : c (quotientPoint N x) =
      characteristicCoordinates G
        (ofContinuousMulEquiv (specifiedInnerContinuousMulEquiv x)) N := by
    apply MulEquiv.ext
    intro z
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective N.val.toSubgroup z
    rw [coordinate_apply_point]
    change quotientPoint N x * quotientPoint N y * (quotientPoint N x)⁻¹ =
      quotientPoint N (x * y * x⁻¹)
    rw [map_mul, map_mul, map_inv]
  exact ((continuous_of_discreteTopology (f := c)).comp
    (QuotientGroup.continuous_mk (N := N.val.toSubgroup))).congr he

/-- The inner subgroup is closed for this automorphism topology. -/
theorem isClosed_innerSubgroup_of_topologicallyFinitelyGenerated
    (hG : FiniteGeneration.TopologicallyFinitelyGenerated G) :
    IsClosed (innerSubgroup G : Set (ContinuousAut G)) := by
  let : T2Space (ContinuousAut G) := t2Space_of_topologicallyFinitelyGenerated hG
  have he : (innerSubgroup G : Set (ContinuousAut G)) =
      range (fun x : G => ofContinuousMulEquiv (specifiedInnerContinuousMulEquiv x)) := by
    ext a
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨x, Subtype.ext hx⟩
    · rintro ⟨x, rfl⟩
      exact ⟨x, rfl⟩
  rw [he]
  exact (isCompact_range continuous_innerAutomorphism).isClosed

/-- The quotient topology on the continuous outer group is profinite. -/
theorem outer_profinite_of_topologicallyFinitelyGenerated
    (hG : FiniteGeneration.TopologicallyFinitelyGenerated G) :
    CompactSpace (Outer G) ∧ T2Space (Outer G) ∧ TotallyDisconnectedSpace (Outer G) := by
  let : CompactSpace (ContinuousAut G) := compactSpace_of_topologicallyFinitelyGenerated hG
  let : T2Space (ContinuousAut G) := t2Space_of_topologicallyFinitelyGenerated hG
  let : TotallyDisconnectedSpace (ContinuousAut G) :=
    totallyDisconnectedSpace_of_topologicallyFinitelyGenerated hG
  let : IsClosed (innerSubgroup G : Set (ContinuousAut G)) :=
    isClosed_innerSubgroup_of_topologicallyFinitelyGenerated hG
  exact ⟨inferInstance, inferInstance,
    totallyDisconnectedSpace_quotient_closedNormal (innerSubgroup G) inferInstance⟩

end ProCGroups.ContinuousAut
