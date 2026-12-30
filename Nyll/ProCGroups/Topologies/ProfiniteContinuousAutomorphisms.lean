/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.GroupTheory.OrderOfElement
public import Nyll.ProCGroups.Topologies.TopologicallyCharacteristicSubgroups
public import Nyll.ProCGroups.GroupTheory.OuterAutomorphismWitness
public import Nyll.ProCGroups.Profinite.OpenSubgroups
public import Nyll.ProCGroups.Topologies.Conjugation

/-! # Finite quotient coordinates for continuous automorphisms -/

@[expose] public section

noncomputable section

namespace ProCGroups

universe u v

variable (G : Type u) [Group G] [TopologicalSpace G]

/-- Continuous group automorphisms, with multiplication inherited from composition. -/
def continuousAutSubgroup : Subgroup (MulAut G) where
  carrier := {e | Continuous e ∧ Continuous e.symm}
  one_mem' := ⟨continuous_id, continuous_id⟩
  mul_mem' ha hb := ⟨ha.1.comp hb.1, hb.2.comp ha.2⟩
  inv_mem' ha := ⟨ha.2, ha.1⟩

/-- Continuous automorphisms with their group structure. -/
abbrev ContinuousAut := continuousAutSubgroup G

namespace ContinuousAut

variable {G}

/-- The group of continuous automorphisms acts by actual continuous equivalences. -/
def toContinuousMulEquiv (a : ContinuousAut G) : G ≃ₜ* G where
  toMulEquiv := a.val
  continuous_toFun := a.property.1
  continuous_invFun := a.property.2

/-- Turn a continuous equivalence into a member of the automorphism group. -/
def ofContinuousMulEquiv (a : G ≃ₜ* G) : ContinuousAut G :=
  ⟨a.toMulEquiv, a.continuous_toFun, a.continuous_invFun⟩

variable [IsTopologicalGroup G]

/-- Reduction on any characteristic finite quotient is a group homomorphism. -/
def onCharacteristicQuotient (N : Subgroup G) [N.TopologicallyCharacteristic] :
    ContinuousAut G →* MulAut (G ⧸ N) where
  toFun a := Subgroup.TopologicallyCharacteristic.quotientMulEquiv inferInstance
    (toContinuousMulEquiv a)
  map_one' := by
    apply MulEquiv.ext
    intro z
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N z
    rfl
  map_mul' a b := by
    apply MulEquiv.ext
    intro z
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N z
    rfl

variable (G)

/-- The inner automorphisms inside the continuous automorphism group. -/
def innerSubgroup : Subgroup (ContinuousAut G) :=
  (MulAut.innerSubgroup G).comap (continuousAutSubgroup G).subtype

instance : (innerSubgroup G).Normal := Subgroup.Normal.comap inferInstance _

/-- The outer group of the continuous automorphisms. -/
abbrev Outer := ContinuousAut G ⧸ innerSubgroup G

/-- The quotient by continuous inner automorphisms maps into the algebraic
outer automorphism group, preserving the class of each continuous automorphism. -/
def algebraicOuter : Outer G →* MulAut.Outer G :=
  QuotientGroup.lift (innerSubgroup G)
    ((MulAut.toOuter G).comp (continuousAutSubgroup G).subtype) (fun a h =>
      (QuotientGroup.eq_one_iff (N := MulAut.innerSubgroup G) a.val).mpr h)

omit [IsTopologicalGroup G] in
/-- Passing to the algebraic outer group detects equality of classes of
continuous automorphisms. -/
theorem algebraicOuter_injective : Function.Injective (algebraicOuter G) := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply bot_unique
  intro a ha
  obtain ⟨e, rfl⟩ := QuotientGroup.mk'_surjective (innerSubgroup G) a
  have he : MulAut.toOuter G e.val = 1 := ha
  exact (Subgroup.mem_bot).mpr ((QuotientGroup.eq_one_iff _).mpr
    ((QuotientGroup.eq_one_iff (N := MulAut.innerSubgroup G) e.val).mp he))

end ContinuousAut

namespace ContinuousAut

variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The finite quotients that are canonical for all continuous automorphisms. -/
abbrev CharacteristicOpenNormal :=
  {N : OpenNormalSubgroup G // N.toSubgroup.TopologicallyCharacteristic}

/-- The corresponding finite quotient of the original group. -/
abbrev characteristicQuotient (N : CharacteristicOpenNormal G) := G ⧸ N.val.toSubgroup

local notation "Q[" N "]" => characteristicQuotient G N

local instance discreteAutTopology (N : CharacteristicOpenNormal G) :
    TopologicalSpace (MulAut (Q[N])) := ⊥

local instance discreteAut (N : CharacteristicOpenNormal G) :
    DiscreteTopology (MulAut (Q[N])) := ⟨rfl⟩

/-- Reduce a continuous automorphism on every characteristic open quotient. -/
def characteristicCoordinates :
    ContinuousAut G →* (∀ N : CharacteristicOpenNormal G, MulAut (Q[N])) where
  toFun a N :=
    let _ : N.val.toSubgroup.TopologicallyCharacteristic := N.property
    onCharacteristicQuotient N.val.toSubgroup a
  map_one' := funext fun N =>
    let _ : N.val.toSubgroup.TopologicallyCharacteristic := N.property
    map_one (onCharacteristicQuotient N.val.toSubgroup)
  map_mul' a b := funext fun N =>
    let _ : N.val.toSubgroup.TopologicallyCharacteristic := N.property
    map_mul (onCharacteristicQuotient N.val.toSubgroup) a b

/-- The continuous automorphism group carries its finite-quotient topology. -/
instance : TopologicalSpace (ContinuousAut G) :=
  TopologicalSpace.induced (characteristicCoordinates G) inferInstance

/-- Composition and inversion are continuous in the finite-quotient topology. -/
instance : IsTopologicalGroup (ContinuousAut G) :=
  isTopologicalGroup_induced (characteristicCoordinates G)

/-- Each finite quotient coordinate is continuous. -/
theorem continuous_characteristicCoordinate (N : CharacteristicOpenNormal G) :
    Continuous (fun a : ContinuousAut G => characteristicCoordinates G a N) :=
  (continuous_apply N).comp continuous_induced_dom


/-- At the identity, finitely many characteristic quotient coordinates
suffice to lie in any specified open neighbourhood. -/
theorem exists_finset_characteristicQuotients_of_isOpen
    {U : Set (ContinuousAut G)} (hU : IsOpen U) (h1 : 1 ∈ U) :
    ∃ S : Finset (CharacteristicOpenNormal G), ∀ a : ContinuousAut G,
      (∀ N ∈ S, characteristicCoordinates G a N = 1) → a ∈ U := by
  classical
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hU
  have hv : V ∈ nhds (characteristicCoordinates G 1) := hV.mem_nhds h1
  rw [nhds_pi, Filter.mem_pi'] at hv
  obtain ⟨S, t, ht, hle⟩ := hv
  refine ⟨S, fun a ha => hle ?_⟩
  intro N hN
  have hval : characteristicCoordinates G a N = characteristicCoordinates G 1 N := by
    exact (ha N (Finset.mem_coe.mp hN)).trans
      (congrFun (map_one (characteristicCoordinates G)) N).symm
  rw [hval]
  exact mem_of_mem_nhds (ht N)

/-- Every continuous automorphism has a positive power in any open identity
neighbourhood, because its finitely many relevant quotient actions have
finite order. -/
theorem exists_pow_mem_of_isOpen [CompactSpace G]
    {U : Set (ContinuousAut G)} (hU : IsOpen U) (h1 : 1 ∈ U) (a : ContinuousAut G) :
    ∃ m : ℕ, 0 < m ∧ a ^ m ∈ U := by
  classical
  obtain ⟨S, hS⟩ := exists_finset_characteristicQuotients_of_isOpen G hU h1
  let m := ∏ N ∈ S, orderOf (characteristicCoordinates G a N)
  have hpos (N : CharacteristicOpenNormal G) :
      0 < orderOf (characteristicCoordinates G a N) := by
    let Q := characteristicQuotient G N
    let : Finite Q := openNormalSubgroup_finiteQuotient N.val
    let : Finite (MulAut Q) := Finite.of_injective (fun e : MulAut Q => (e : Q → Q))
      DFunLike.coe_injective
    exact orderOf_pos _
  refine ⟨m, Finset.prod_pos (fun N _ => hpos N), hS _ (fun N hNS => ?_)⟩
  have hdvd : orderOf (characteristicCoordinates G a N) ∣ m :=
    Finset.dvd_prod_of_mem _ hNS
  rw [map_pow]
  change characteristicCoordinates G a N ^ m = 1
  exact orderOf_dvd_iff_pow_eq_one.mp hdvd

section Conjugation

variable {P : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
  (D : Subgroup P) [D.Normal]

/-- Conjugation by the ambient group acts by continuous automorphisms on
the normal subgroup. -/
def normalConjugation : P →* ContinuousAut D where
  toFun x := ofContinuousMulEquiv (Subgroup.conjNormalContinuousMulEquiv D x)
  map_one' := Subtype.ext (map_one (MulAut.conjNormal (H := D)))
  map_mul' x y := Subtype.ext (map_mul (MulAut.conjNormal (H := D)) x y)

variable [CompactSpace D]

/-- Conjugation is continuous for the topology defined by all finite
characteristic quotients of the normal subgroup. -/
theorem continuous_normalConjugation : Continuous (normalConjugation D) := by
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro N
  let Q := characteristicQuotient D N
  let q := QuotientGroup.mk' N.val.toSubgroup
  let : Finite Q := openNormalSubgroup_finiteQuotient N.val
  let : DiscreteTopology Q := QuotientGroup.discreteTopology N.val.isOpen
  let ev : MulAut Q → Q → Q := fun a => a
  have hinj : Function.Injective ev := fun _ _ h => DFunLike.coe_injective h
  let : Finite (MulAut Q) := Finite.of_injective ev hinj
  have hcont : Continuous ev := continuous_of_discreteTopology
  apply (hcont.isClosedEmbedding hinj).isEmbedding.continuous_iff.mpr
  apply continuous_pi
  intro z
  obtain ⟨d, rfl⟩ := QuotientGroup.mk'_surjective N.val.toSubgroup z
  change Continuous (fun b : P => q (MulAut.conjNormal b d))
  apply (QuotientGroup.continuous_mk (N := N.val.toSubgroup)).comp
  exact ((continuous_id.mul continuous_const).mul continuous_inv).subtype_mk _

/-- Conjugation followed by passage to the outer class. -/
def normalOuterConjugation : P →ₜ* Outer D :=
  (⟨QuotientGroup.mk' (innerSubgroup D), QuotientGroup.continuous_mk⟩ :
    ContinuousAut D →ₜ* Outer D).comp (⟨normalConjugation D, continuous_normalConjugation D⟩)

/-- The outer conjugation by an element of the normal subgroup is trivial. -/
theorem normalOuterConjugation_eq_one (d : D) : normalOuterConjugation D d.val = 1 := by
  apply (QuotientGroup.eq_one_iff (N := innerSubgroup D) _).mpr
  refine ⟨d, ?_⟩
  ext x
  rfl

variable {Γ : Type v} [Group Γ] [TopologicalSpace Γ] [T2Space Γ] [CompactSpace P]
  (π : P →ₜ* Γ) (hπ : Function.Surjective π) [CompactSpace π.toMonoidHom.ker]

/-- A marked profinite quotient acts continuously on the outer automorphism
group of its original kernel. -/
def quotientOuterAction : Γ →ₜ* Outer π.toMonoidHom.ker := by
  let D₀ := π.toMonoidHom.ker
  let f := normalOuterConjugation D₀
  let e := QuotientGroup.quotientKerEquivOfSurjective π.toMonoidHom hπ
  let g := QuotientGroup.lift D₀ f.toMonoidHom
    (fun x hx => normalOuterConjugation_eq_one D₀ (⟨x, hx⟩ : D₀))
  let a := g.comp e.symm.toMonoidHom
  refine ⟨a, (π.continuous.isClosedMap.isQuotientMap π.continuous hπ).continuous_iff.mpr ?_⟩
  have he (x : P) : e.symm (π x) = QuotientGroup.mk x := e.symm_apply_eq.mpr rfl
  have hcomp : a ∘ π = f := by
    funext x
    change g (e.symm (π x)) = f x
    exact congrArg g (he x)
  change Continuous ((a : Γ → Outer D₀) ∘ (π : P → Γ))
  rw [hcomp]
  exact f.continuous

/-- Evaluate the descended action using any original representative of the
arithmetic element. -/
theorem quotientOuterAction_apply (x : P) :
    quotientOuterAction π hπ (π x) = normalOuterConjugation π.toMonoidHom.ker x := by
  let D₀ := π.toMonoidHom.ker
  let e := QuotientGroup.quotientKerEquivOfSurjective π.toMonoidHom hπ
  let g := QuotientGroup.lift D₀ (normalOuterConjugation D₀).toMonoidHom
    (fun y hy => normalOuterConjugation_eq_one D₀ (⟨y, hy⟩ : D₀))
  exact congrArg g (e.symm_apply_eq.mpr rfl : e.symm (π x) = QuotientGroup.mk x)

end Conjugation

end ContinuousAut

end ProCGroups
