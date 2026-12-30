/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Generation.Basic
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-! # Conjugation in a metabelian group with cyclic derived coordinates -/

@[expose] public section

noncomputable section

open scoped commutatorElement

namespace ProCGroups

variable {M A R : Type*} [Group M] [CommGroup A] [CommRing R]

/-- The commutator as an element of the kernel of a homomorphism to an abelian group. -/
def kernelCommutator (p : M →* A) (x y : M) : p.ker :=
  ⟨⁅x, y⁆, by
    change p ⁅x, y⁆ = 1
    rw [map_commutatorElement]
    exact (Commute.all (p x) (p y)).commutator_eq⟩

private def displacement (p : M →* A) (f : M →* M) (hf : ∀ x, p (f x) = p x) (x : M) :
    p.ker :=
  ⟨f x * x⁻¹, by
    change p (f x * x⁻¹) = 1
    rw [map_mul, map_inv, hf, mul_inv_cancel]⟩

private theorem commutator_displacement_coordinate
    (p : M →* A) (μ : A →* R) (E : Additive p.ker ≃+ R)
    (hE : ∀ (z : M) (k : p.ker), E (Additive.ofMul (MulAut.conjNormal z k)) =
      μ (p z) * E (Additive.ofMul k))
    (f : M →* M) (hf : ∀ x, p (f x) = p x) (x y : M) :
    let u := displacement p f hf x
    let v := displacement p f hf y
    E (Additive.ofMul (kernelCommutator p (f x) (f y))) =
      E (Additive.ofMul (kernelCommutator p x y)) +
        (1 - μ (p y)) * E (Additive.ofMul u) + (μ (p x) - 1) * E (Additive.ofMul v) := by
  intro u v
  have h :
      kernelCommutator p (f x) (f y) =
        u * MulAut.conjNormal x v * kernelCommutator p x y *
          MulAut.conjNormal y u⁻¹ * v⁻¹ := by
    apply Subtype.ext
    change ⁅f x, f y⁆ =
      (f x * x⁻¹) * (x * (f y * y⁻¹) * x⁻¹) * ⁅x, y⁆ *
        (y * (f x * x⁻¹)⁻¹ * y⁻¹) * (f y * y⁻¹)⁻¹
    simp only [commutatorElement_def]
    group
  rw [h]
  simp only [ofMul_mul, map_add, hE, ofMul_inv, map_neg]
  ring

/-- An IA map preserves the augmentation of the coordinate of a commutator of two lifts. -/
theorem augment_commutator_coordinate_of_IA
    {S : Type*} [CommRing S] (p : M →* A) (μ : A →* R) (E : Additive p.ker ≃+ R)
    (hAct : ∀ (z : M) (k : p.ker), E (Additive.ofMul (MulAut.conjNormal z k)) =
      μ (p z) * E (Additive.ofMul k))
    (ε : R →+* S) (hε : ∀ v, ε (μ v) = 1)
    (f : M →* M) (hf : ∀ z, p (f z) = p z) (x y : M) :
    ε (E (Additive.ofMul (kernelCommutator p (f x) (f y)))) =
      ε (E (Additive.ofMul (kernelCommutator p x y))) := by
  rw [commutator_displacement_coordinate p μ E hAct f hf x y]
  simp only [map_add, map_mul, map_sub, map_one, hε, sub_self, zero_mul, add_zero]

section Peripheral

variable [TopologicalSpace M] [IsTopologicalGroup M] [T2Space M]
  [TopologicalSpace R]
variable {S : Type*} [CommRing S] [TopologicalSpace S] [CompactSpace S]

private theorem exists_coefficient_of_mem_closure_zpowers
    (p : M →* A) (E : Additive p.ker ≃+ R) (hE : Continuous E.symm)
    (c : S →+* R) (hc : Continuous c) {γ κ : p.ker}
    (hγ : E (Additive.ofMul γ) = 1)
    (hκ : (κ : M) ∈ (Subgroup.zpowers (γ : M)).topologicalClosure) :
    ∃ z : S, E (Additive.ofMul κ) = c z := by
  let lift : S → M := fun z => ((E.symm (c z)).toMul : p.ker)
  have hLift : Continuous lift :=
    continuous_subtypeVal.comp (continuous_toMul.comp (hE.comp hc))
  have hz : ↑(Subgroup.zpowers (γ : M)) ⊆ Set.range lift := by
    intro x hx
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    refine ⟨(n : S), ?_⟩
    have hPow : E (Additive.ofMul (γ ^ n)) = c (n : S) := by
      change E (n • Additive.ofMul γ) = _
      rw [map_zsmul, hγ, zsmul_one, map_intCast]
    have h := E.symm_apply_apply (Additive.ofMul (γ ^ n))
    rw [hPow] at h
    exact congrArg (fun z : Additive p.ker => (z.toMul : M)) h
  have hκ' : (κ : M) ∈ closure (↑(Subgroup.zpowers (γ : M)) : Set M) := hκ
  obtain ⟨z, hz⟩ := closure_minimal hz (isCompact_range hLift).isClosed hκ'
  have h : E.symm (c z) = Additive.ofMul κ := Subtype.ext hz
  exact ⟨z, E.eq_symm_apply.mp h.symm⟩

omit [TopologicalSpace M] [IsTopologicalGroup M] [T2Space M] [TopologicalSpace R] in
private theorem displacement_eq_derived_conjugacy
    (p : M →* A) (μ : A →* R) (E : Additive p.ker ≃+ R)
    (hE : ∀ (z : M) (k : p.ker), E (Additive.ofMul (MulAut.conjNormal z k)) =
      μ (p z) * E (Additive.ofMul k))
    (f : M →* M) (hf : ∀ z, p (f z) = p z)
    (k : p.ker) (t : R) (hk : E (Additive.ofMul k) = -t) (z : M)
    (hz : E (Additive.ofMul (displacement p f hf z)) = (μ (p z) - 1) * t) :
    f z = (k : M) * z * (k : M)⁻¹ := by
  have h : displacement p f hf z = k * MulAut.conjNormal z k⁻¹ := by
    change Additive.ofMul (displacement p f hf z) =
      Additive.ofMul (k * MulAut.conjNormal z k⁻¹)
    apply E.injective
    rw [hz, ofMul_mul, map_add, hE, ofMul_inv, map_neg, hk]
    ring
  have h' := congrArg Subtype.val h
  change f z * z⁻¹ = (k : M) * (z * (k : M)⁻¹ * z⁻¹) at h'
  calc
    f z = (f z * z⁻¹) * z := by group
    _ = (k : M) * z * (k : M)⁻¹ := by rw [h']; group

/-- For a two-generated metabelian group with a cyclic semilinear derived coordinate,
a commutator-preserving IA endomorphism is conjugation by an element of the derived kernel
whenever the two coordinate differences satisfy the two-generator relation theorem. -/
theorem exists_conjugation_of_peripheralIA_of_derivedCoordinates
    (p : M →* A) (μ : A →* R) (E : Additive p.ker ≃+ R) (hE : Continuous E.symm)
    (hAct : ∀ (z : M) (k : p.ker), E (Additive.ofMul (MulAut.conjNormal z k)) =
      μ (p z) * E (Additive.ofMul k))
    (c : S →+* R) (hc : Continuous c) (ε : R →+* S) (hεc : ∀ v, ε (c v) = v)
    (hε : ∀ v, ε (μ v) = 1)
    (x y : M) (hxy : Generation.TopologicallyGenerates ({x, y} : Set M))
    (hcomm : E (Additive.ofMul (kernelCommutator p x y)) = 1)
    (hsyzygy : ∀ r s : R, (μ (p x) - 1) * s = (μ (p y) - 1) * r →
      ∃ t, r = (μ (p x) - 1) * t ∧ s = (μ (p y) - 1) * t)
    (f : M →ₜ* M) (hf : ∀ z, p (f z) = p z)
    (hperiph : f ⁅x, y⁆ ∈ (Subgroup.zpowers ⁅x, y⁆).topologicalClosure) :
    ∃ k : p.ker, ∀ z, f z = (k : M) * z * (k : M)⁻¹ := by
  let γ := kernelCommutator p x y
  let κ := kernelCommutator p (f x) (f y)
  have hκ : (κ : M) ∈ (Subgroup.zpowers (γ : M)).topologicalClosure := by
    change ⁅f x, f y⁆ ∈ (Subgroup.zpowers ⁅x, y⁆).topologicalClosure
    rwa [← map_commutatorElement]
  obtain ⟨v, hv⟩ := exists_coefficient_of_mem_closure_zpowers p E hE c hc hcomm hκ
  let r := E (Additive.ofMul (displacement p f.toMonoidHom hf x))
  let s := E (Additive.ofMul (displacement p f.toMonoidHom hf y))
  have hFormula : E (Additive.ofMul κ) =
      1 + (1 - μ (p y)) * r + (μ (p x) - 1) * s := by
    have h := commutator_displacement_coordinate p μ E hAct f.toMonoidHom hf x y
    rw [hcomm] at h
    exact h
  have hv1 : v = 1 := by
    have h := congrArg ε (hv.symm.trans hFormula)
    simpa only [hεc, map_add, map_mul, map_sub, map_one, hε, sub_self,
      zero_mul, add_zero] using h
  have hRel : (μ (p x) - 1) * s = (μ (p y) - 1) * r := by
    rw [hv, hv1, map_one] at hFormula
    linear_combination -hFormula
  obtain ⟨t, hr, hs⟩ := hsyzygy r s hRel
  let k : p.ker := (E.symm (-t)).toMul
  have hk : E (Additive.ofMul k) = -t := E.apply_symm_apply (-t)
  have hx := displacement_eq_derived_conjugacy p μ E hAct f.toMonoidHom hf k t hk x hr
  have hy := displacement_eq_derived_conjugacy p μ E hAct f.toMonoidHom hf k t hk y hs
  let i : M →ₜ* M :=
    { toMonoidHom := (MulAut.conj (k : M)).toMonoidHom
      continuous_toFun := (continuous_const.mul continuous_id).mul continuous_const }
  have hfi : f = i := by
    apply Generation.continuousMonoidHom_ext_of_topologicallyGenerates hxy
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · exact hx
    · have hzy : z = y := Set.mem_singleton_iff.mp hz
      subst z
      exact hy
  exact ⟨k, fun z => DFunLike.congr_fun hfi z⟩

end Peripheral

end ProCGroups
