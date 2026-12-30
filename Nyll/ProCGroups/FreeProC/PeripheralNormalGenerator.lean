/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProC.DerivedCyclicCoordinates

/-! # Derived coordinates at a closed normal generator -/

@[expose] public section

noncomputable section

namespace ProCGroups

variable {M A R S : Type*} [Group M] [CommGroup A] [CommRing R] [CommRing S]
  [TopologicalSpace M] [IsTopologicalGroup M] [T2Space M] [CompactSpace M]
  [TopologicalSpace A] [T2Space A] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R]
  [TopologicalSpace S] [CompactSpace S]

omit [CompactSpace M] [TopologicalSpace A] [T2Space A] [IsTopologicalRing R] [T2Space R] in
/-- A closed cyclic subgroup in additive coordinates is contained in the compact scalar line. -/
theorem exists_scalar_of_mem_closure_zpowers
    (p : M →* A) (E : Additive p.ker ≃+ R) (hE : Continuous E.symm)
    (c : S →+* R) (hc : Continuous c) (hmul : ∀ x : R, Continuous fun z : R => z * x)
    {γ κ : p.ker} (hκ : (κ : M) ∈ (Subgroup.zpowers (γ : M)).topologicalClosure) :
    ∃ z : S, E (Additive.ofMul κ) = c z * E (Additive.ofMul γ) := by
  let u := E (Additive.ofMul γ)
  let lift : S → M := fun z => ((E.symm (c z * u)).toMul : p.ker)
  have hLift : Continuous lift :=
    continuous_subtypeVal.comp (continuous_toMul.comp (hE.comp ((hmul u).comp hc)))
  have hz : ↑(Subgroup.zpowers (γ : M)) ⊆ Set.range lift := by
    intro x hx
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    refine ⟨(n : S), ?_⟩
    have hPow : E (Additive.ofMul (γ ^ n)) = c (n : S) * u := by
      change E (n • Additive.ofMul γ) = _
      rw [map_zsmul, zsmul_eq_mul, map_intCast]
    have h := E.symm_apply_apply (Additive.ofMul (γ ^ n))
    rw [hPow] at h
    exact congrArg (fun z : Additive p.ker => (z.toMul : M)) h
  have hκ' : (κ : M) ∈ closure (↑(Subgroup.zpowers (γ : M)) : Set M) := hκ
  obtain ⟨z, hz⟩ := closure_minimal hz (isCompact_range hLift).isClosed hκ'
  have h : E.symm (c z * u) = Additive.ofMul κ := Subtype.ext hz
  exact ⟨z, E.eq_symm_apply.mp h.symm⟩

/-- A continuous IA map preserving the closed cyclic subgroup of a normal generator of its
derived kernel acts on that kernel by a single coefficient scalar. -/
theorem exists_scalar_on_derivedKernel_of_peripheralIA
    (p : M →ₜ* A) (μ : A →* R) (E : Additive (p.toMonoidHom.ker) ≃+ R)
    (hE : Continuous E) (hE' : Continuous E.symm)
    (hAct : ∀ (g : M) (k : p.toMonoidHom.ker),
      E (Additive.ofMul (MulAut.conjNormal g k)) = μ (p g) * E (Additive.ofMul k))
    (c : S →+* R) (hc : Continuous c)
    (γ : p.toMonoidHom.ker)
    (hγ : (Subgroup.normalClosure ({(γ : M)} : Set M)).topologicalClosure = p.toMonoidHom.ker)
    (f : M →ₜ* M) (hf : ∀ g, p (f g) = p g)
    (hperiph : f γ ∈ (Subgroup.zpowers (γ : M)).topologicalClosure) :
    ∃ z : S, ∀ k : p.toMonoidHom.ker,
      E (Additive.ofMul (⟨f k, (hf k).trans k.property⟩ : p.toMonoidHom.ker)) =
        c z * E (Additive.ofMul k) := by
  let K := p.toMonoidHom.ker
  let fK : K →* K :=
    { toFun := fun k => ⟨f k, (hf k).trans k.property⟩
      map_one' := Subtype.ext (map_one f)
      map_mul' := fun x y => Subtype.ext (map_mul f (x : M) (y : M)) }
  have hfK : Continuous fK := (f.continuous.comp continuous_subtypeVal).subtype_mk _
  obtain ⟨z, hz⟩ := exists_scalar_of_mem_closure_zpowers p.toMonoidHom E hE' c hc
    (fun x => continuous_id.mul continuous_const) (γ := γ) (κ := fK γ) hperiph
  let scale : R →+ R :=
    { toFun := fun w => c z * w
      map_zero' := mul_zero _
      map_add' := fun x y => mul_add _ x y }
  let χ : Additive K →+ R := E.toAddMonoidHom.comp fK.toAdditive - scale.comp E.toAddMonoidHom
  let L : Subgroup K := χ.toMultiplicative.ker
  have hL (k : K) : k ∈ L ↔
      E (Additive.ofMul (fK k)) = c z * E (Additive.ofMul k) := by
    change χ (Additive.ofMul k) = 0 ↔ _
    change E (Additive.ofMul (fK k)) - c z * E (Additive.ofMul k) = 0 ↔ _
    exact sub_eq_zero
  have hClosed : IsClosed (L : Set K) := by
    have hLeft : Continuous fun k : K => E (Additive.ofMul (fK k)) :=
      hE.comp (continuous_ofMul.comp hfK)
    have hRight : Continuous fun k : K => c z * E (Additive.ofMul k) :=
      continuous_const.mul (hE.comp continuous_ofMul)
    have hset : (L : Set K) =
        {k | E (Additive.ofMul (fK k)) = c z * E (Additive.ofMul k)} :=
      Set.ext hL
    rw [hset]
    exact isClosed_eq hLeft hRight
  let N := L.map K.subtype
  have hN : IsClosed (N : Set M) := by
    have hK : IsClosed (K : Set M) := (isClosed_singleton (x := (1 : A))).preimage p.continuous
    let : CompactSpace K := hK.isClosedEmbedding_subtypeVal.compactSpace
    exact (hClosed.isCompact.image continuous_subtypeVal).isClosed
  have hNormal : N.Normal := by
    constructor
    intro n hn g
    obtain ⟨k, hk, rfl⟩ := hn
    refine ⟨MulAut.conjNormal g k, (hL _).mpr ?_, rfl⟩
    have heq : fK (MulAut.conjNormal g k) = MulAut.conjNormal (f g) (fK k) := by
      apply Subtype.ext
      change f (g * k * g⁻¹) = f g * f k * (f g)⁻¹
      rw [map_mul, map_mul, map_inv]
    rw [heq, hAct, hf, hAct, (hL k).mp hk]
    ac_rfl
  have hγN : ({(γ : M)} : Set M) ⊆ N := by
    intro w hw
    obtain rfl := Set.mem_singleton_iff.mp hw
    exact ⟨γ, (hL γ).mpr hz, rfl⟩
  have hKN : K ≤ N := by
    change p.toMonoidHom.ker ≤ N
    rw [← hγ]
    exact Subgroup.topologicalClosure_minimal _ (Subgroup.normalClosure_le_normal hγN) hN
  refine ⟨z, fun k => (hL k).mp ?_⟩
  obtain ⟨l, hl, hkl⟩ := hKN k.property
  exact (Subtype.ext hkl : l = k) ▸ hl

end ProCGroups
