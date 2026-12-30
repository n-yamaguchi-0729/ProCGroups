/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.SigmaMixedFunctoriality
public import Nyll.ProCGroups.Abelian.ArithmeticMixedCongr
public import Nyll.ProCGroups.Abelian.SigmaExactSequence

/-!
# Mixed quotients under a change of primes

A quotient with kernel contained in the mixed kernel preserves the mixed quotient.
For nested prime sets the smaller mixed quotient can be recovered from the larger one,
with its original full abelianization and arithmetic projection.
-/

@[expose] public section

noncomputable section

open ProCGroups ProCGroups.ProC

namespace ProCGroups.Abelian.MixedAbelianProSigma

universe u v

/-- Recomputing a mixed quotient after dividing by a subgroup of its kernel
does not change it. This applies without restricting the intermediate
quotient to a geometrically metabelian one. -/
theorem kernel_eq_comap_of_ker_le_mixedKernel
    {G H : Type u} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [IsTopologicalGroup G] [IsTopologicalGroup H] [CompactSpace G] [CompactSpace H]
    [T2Space G] [T2Space H] [TotallyDisconnectedSpace G]
    (sigma : Set ℕ) (f : G →ₜ* H) (hf : Function.Surjective f)
    (hker : f.ker ≤ kernel sigma G) :
    kernel sigma G = (kernel sigma H).comap f.toMonoidHom := by
  let m := mk (G := G) sigma
  have hmk : f.ker ≤ m.ker := by
    intro x hx
    exact (QuotientGroup.eq_one_iff x).2 (hker hx)
  let q := f.toMonoidHom.liftOfSurjective hf ⟨m.toMonoidHom, hmk⟩
  have hq (x : G) : q (f x) = m x := f.toMonoidHom.liftOfRightInverse_comp_apply _ _ _ x
  have hquotient := f.continuous.isClosedMap.isQuotientMap f.continuous hf
  have hc : Continuous q := hquotient.continuous_iff.2
    (m.continuous.congr (fun x => (hq x).symm))
  let s : H →ₜ* Quotient (G := G) sigma := ⟨q, hc⟩
  have hN := kernel_le_ker_to_mixedQuotient sigma s
  apply le_antisymm
  · exact Subgroup.map_le_iff_le_comap.mp (map_kernel_le sigma f)
  · intro x hx
    apply (QuotientGroup.eq_one_iff x).mp
    change m x = 1
    rw [← hq x]
    exact hN hx

section Arithmetic

variable {P Q : Type u} [Group P] [Group Q] [TopologicalSpace P] [TopologicalSpace Q]
  [IsTopologicalGroup P] [IsTopologicalGroup Q] [CompactSpace P] [CompactSpace Q]
  [T2Space P] [T2Space Q] [TotallyDisconnectedSpace P]
  {Γ : Type v} [Group Γ] [TopologicalSpace Γ] [T2Space Γ]
  (sigma : Set ℕ) (π : P →ₜ* Γ) (ρ : Q →ₜ* Γ)
  (f : P →ₜ* Q) (hf : Function.Surjective f) (h : ∀ x, ρ (f x) = π x)
  (hker : f.ker ≤ arithmeticKernel sigma π.ker)

local instance compactOriginalKernel {A B : Type*} [Group A] [TopologicalSpace A]
    [CompactSpace A] [Group B] [TopologicalSpace B] [T2Space B] (q : A →ₜ* B) :
    CompactSpace q.ker := q.isClosed_ker.isClosedEmbedding_subtypeVal.compactSpace

include hf h hker in
/-- The original marked geometric mixed kernel pulls back through any
intermediate arithmetic quotient lying below it. -/
theorem arithmeticKernel_eq_comap_of_ker_le_mixedKernel :
    arithmeticKernel sigma π.ker = (arithmeticKernel sigma ρ.ker).comap f.toMonoidHom := by
  let d : π.ker →ₜ* ρ.ker :=
    { toFun x := ⟨f x.val, (h x.val).trans x.property⟩
      map_one' := Subtype.ext f.map_one
      map_mul' x y := Subtype.ext (f.map_mul x.val y.val)
      continuous_toFun := (f.continuous_toFun.comp continuous_subtypeVal).subtype_mk _ }
  have hd : Function.Surjective d := by
    intro y
    obtain ⟨x, hx⟩ := hf y.val
    have hxP : π x = 1 := (h x).symm.trans ((congrArg ρ hx).trans y.property)
    exact ⟨⟨x, hxP⟩, Subtype.ext hx⟩
  have hdker : d.ker ≤ kernel sigma π.ker := by
    intro x hx
    have hfx : f x.val = 1 := congrArg Subtype.val (show d x = 1 from hx)
    obtain ⟨y, hy, hyx⟩ := hker hfx
    exact (Subtype.ext hyx : y = x) ▸ hy
  have hN := kernel_eq_comap_of_ker_le_mixedKernel sigma d hd hdker
  apply le_antisymm
  · exact arithmeticKernel_le_comap_of_comm sigma π ρ f (ContinuousMonoidHom.id Γ) h
  · intro x hx
    obtain ⟨y, hy, hyx⟩ := hx
    have hxP : π x = 1 :=
      (h x).symm.trans ((congrArg ρ hyx).symm.trans y.property)
    let z : π.ker := ⟨x, hxP⟩
    have hzy : d z = y := Subtype.ext hyx.symm
    have hz : z ∈ kernel sigma π.ker := by
      apply hN.ge
      change d z ∈ kernel sigma ρ.ker
      rwa [hzy]
    exact ⟨z, hz, rfl⟩

/-- Comparison of the two actual arithmetic mixed quotients associated to
an intermediate quotient that leaves the specified mixed quotient intact. -/
def arithmeticMixedEquivOfKerLeMixedKernel :
    ArithmeticQuotient sigma π.ker ≃ₜ* ArithmeticQuotient sigma ρ.ker := by
  let q := arithmeticMap sigma π ρ f (ContinuousMonoidHom.id Γ) h
  have hq : Function.Injective q := by
    apply (injective_iff_map_eq_one q).mpr
    intro z hz
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (arithmeticKernel sigma π.ker) z
    apply (QuotientGroup.eq_one_iff x).mpr
    apply (arithmeticKernel_eq_comap_of_ker_le_mixedKernel sigma π ρ f hf h hker).ge
    exact (QuotientGroup.eq_one_iff (f x)).mp hz
  exact ContinuousMulEquiv.ofBijectiveCompactToT2 q.toMonoidHom q.continuous
    ⟨hq, arithmeticMap_surjective sigma π ρ f (ContinuousMonoidHom.id Γ) h hf⟩

@[simp] theorem arithmeticMixedEquivOfKerLeMixedKernel_apply_mk (x : P) :
    arithmeticMixedEquivOfKerLeMixedKernel sigma π ρ f hf h hker
        (arithmeticMk sigma π.ker x) =
      arithmeticMk sigma ρ.ker (f x) := rfl

theorem arithmeticMixedEquivOfKerLeMixedKernel_over_base
    (x : ArithmeticQuotient sigma π.ker) :
    arithmeticProjection sigma ρ
        (arithmeticMixedEquivOfKerLeMixedKernel sigma π ρ f hf h hker x) =
      arithmeticProjection sigma π x :=
  arithmeticMap_over_base sigma π ρ f (ContinuousMonoidHom.id Γ) h x

end Arithmetic

section ChangePrimes

variable {P Q : Type u} [Group P] [Group Q] [TopologicalSpace P] [TopologicalSpace Q]
  [IsTopologicalGroup P] [IsTopologicalGroup Q] [CompactSpace P] [CompactSpace Q]
  [T2Space P] [T2Space Q] [TotallyDisconnectedSpace P] [TotallyDisconnectedSpace Q]
  {Γ : Type v} [Group Γ] [TopologicalSpace Γ] [T2Space Γ]
  (π : P →ₜ* Γ) (ρ : Q →ₜ* Γ) {sigma tau : Set ℕ} (h : tau ⊆ sigma)

local instance compactChangedPrimeKernel {A B : Type*} [Group A] [TopologicalSpace A]
    [CompactSpace A] [Group B] [TopologicalSpace B] [T2Space B] (q : A →ₜ* B) :
    CompactSpace q.ker := q.isClosed_ker.isClosedEmbedding_subtypeVal.compactSpace

/-- The natural map that reduces the primes in the second stage of the mixed quotient. -/
def arithmeticChangeSigma (ν : P →ₜ* Γ) :
    ArithmeticQuotient sigma ν.ker →ₜ* ArithmeticQuotient tau ν.ker :=
  QuotientGroup.mapContinuousMonoidHom (ContinuousMonoidHom.id P) (by
    rintro x ⟨d, hd, rfl⟩
    exact ⟨d, kernel_antitone tau h hd, rfl⟩)

omit [T2Space P] [TotallyDisconnectedSpace P] in
@[simp] theorem arithmeticChangeSigma_apply_mk (ν : P →ₜ* Γ) (x : P) :
    arithmeticChangeSigma h ν (arithmeticMk sigma ν.ker x) = arithmeticMk tau ν.ker x := rfl

private def arithmeticMixedRecompute
    {A : Type u} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [CompactSpace A] [T2Space A] [TotallyDisconnectedSpace A] (ν : A →ₜ* Γ) :
    ArithmeticQuotient tau ν.ker ≃ₜ* ArithmeticQuotient tau (arithmeticProjection sigma ν).ker :=
  arithmeticMixedEquivOfKerLeMixedKernel tau ν (arithmeticProjection sigma ν)
    (arithmeticMk sigma ν.ker) (QuotientGroup.mk'_surjective (arithmeticKernel sigma ν.ker))
    (arithmeticProjection_apply_mk sigma ν) (by
      intro x hx
      obtain ⟨d, hd, hdx⟩ := (QuotientGroup.eq_one_iff x).mp hx
      exact ⟨d, kernel_antitone tau h hd, hdx⟩)

private theorem arithmeticMixedRecompute_changeSigma
    {A : Type u} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [CompactSpace A] [T2Space A] [TotallyDisconnectedSpace A] (ν : A →ₜ* Γ)
    (x : ArithmeticQuotient sigma ν.ker) :
    arithmeticMixedRecompute h ν (arithmeticChangeSigma h ν x) =
      arithmeticMk tau (arithmeticProjection sigma ν).ker x := by
  obtain ⟨z, rfl⟩ := QuotientGroup.mk'_surjective (arithmeticKernel sigma ν.ker) x
  rfl

private theorem arithmeticMixedRecompute_over_base
    {A : Type u} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [CompactSpace A] [T2Space A] [TotallyDisconnectedSpace A] (ν : A →ₜ* Γ)
    (x : ArithmeticQuotient tau ν.ker) :
    arithmeticProjection tau (arithmeticProjection sigma ν) (arithmeticMixedRecompute h ν x) =
      arithmeticProjection tau ν x := by
  obtain ⟨z, rfl⟩ := QuotientGroup.mk'_surjective (arithmeticKernel tau ν.ker) x
  rfl

/-- An original marked mixed isomorphism descends after decreasing Sigma,
and the descended map induces precisely the same full first quotient. -/
theorem exists_arithmeticMixedEquiv_of_subset
    (E : ArithmeticQuotient sigma π.ker ≃ₜ* ArithmeticQuotient sigma ρ.ker)
    (hE : ∀ x, arithmeticProjection sigma ρ (E x) = arithmeticProjection sigma π x) :
    ∃ (e : ArithmeticQuotient tau π.ker ≃ₜ* ArithmeticQuotient tau ρ.ker)
      (he : ∀ x, arithmeticProjection tau ρ (e x) = arithmeticProjection tau π x),
      (∀ x, e (arithmeticChangeSigma h π x) = arithmeticChangeSigma h ρ (E x)) ∧
      firstEquivOfMarked tau π ρ e he = firstEquivOfMarked sigma π ρ E hE := by
  let s := arithmeticProjection sigma π
  let t := arithmeticProjection sigma ρ
  have hk : s.ker.map E.toMulEquiv.toMonoidHom = t.ker := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (hE x).trans hx
    · intro hy
      refine ⟨E.symm y, ?_, E.apply_symm_apply y⟩
      exact (hE (E.symm y)).symm.trans ((congrArg t (E.apply_symm_apply y)).trans hy)
  let J := arithmeticCongr tau s.ker t.ker E hk
  let a := arithmeticMixedRecompute h π
  let b := arithmeticMixedRecompute h ρ
  let e := (a.trans J).trans b.symm
  have he (x : ArithmeticQuotient tau π.ker) :
      arithmeticProjection tau ρ (e x) = arithmeticProjection tau π x := by
    have hleft := arithmeticMixedRecompute_over_base h ρ (e x)
    change arithmeticProjection tau t (b (e x)) = _ at hleft
    have hb : b (e x) = J (a x) := b.apply_symm_apply (J (a x))
    rw [hb] at hleft
    exact hleft.symm.trans ((arithmeticCongr_over_base tau s t E hk hE (a x)).trans
      (arithmeticMixedRecompute_over_base h π x))
  have hchange (x : ArithmeticQuotient sigma π.ker) :
      e (arithmeticChangeSigma h π x) = arithmeticChangeSigma h ρ (E x) := by
    apply b.injective
    change b (b.symm (J (a (arithmeticChangeSigma h π x)))) = b (arithmeticChangeSigma h ρ (E x))
    rw [b.apply_symm_apply]
    change J (arithmeticMixedRecompute h π (arithmeticChangeSigma h π x)) =
      arithmeticMixedRecompute h ρ (arithmeticChangeSigma h ρ (E x))
    rw [arithmeticMixedRecompute_changeSigma, arithmeticMixedRecompute_changeSigma]
    exact arithmeticCongr_apply_mk tau s.ker t.ker E hk x
  refine ⟨e, he, hchange, ?_⟩
  apply ContinuousMulEquiv.ext
  intro y
  obtain ⟨x, rfl⟩ := firstProjection_surjective π.ker sigma y
  have hπ (z : ArithmeticQuotient sigma π.ker) :
      firstProjection π.ker tau (arithmeticChangeSigma h π z) = firstProjection π.ker sigma z := by
    obtain ⟨w, rfl⟩ := QuotientGroup.mk'_surjective (arithmeticKernel sigma π.ker) z
    rfl
  have hρ (z : ArithmeticQuotient sigma ρ.ker) :
      firstProjection ρ.ker tau (arithmeticChangeSigma h ρ z) = firstProjection ρ.ker sigma z := by
    obtain ⟨w, rfl⟩ := QuotientGroup.mk'_surjective (arithmeticKernel sigma ρ.ker) z
    rfl
  calc
    _ = firstEquivOfMarked tau π ρ e he
        (firstProjection π.ker tau (arithmeticChangeSigma h π x)) :=
      congrArg (firstEquivOfMarked tau π ρ e he) (hπ x).symm
    _ = firstProjection ρ.ker tau (e (arithmeticChangeSigma h π x)) :=
      firstEquivOfMarked_firstProjection tau π ρ e he _
    _ = firstProjection ρ.ker tau (arithmeticChangeSigma h ρ (E x)) :=
      congrArg (firstProjection ρ.ker tau) (hchange x)
    _ = firstProjection ρ.ker sigma (E x) := hρ (E x)
    _ = _ := (firstEquivOfMarked_firstProjection sigma π ρ E hE x).symm

end ChangePrimes

end ProCGroups.Abelian.MixedAbelianProSigma
