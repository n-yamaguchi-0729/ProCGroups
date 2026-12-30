/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FreeProducts.Malnormality.Basic
public import Nyll.ProCGroups.FreeProducts.Malnormality.SupportedCoordinates
public import Nyll.ProCGroups.ProC.OpenNormalSubgroups.ClosedAndCosets

/-!
# A lifting criterion for malnormality

An outside element moves the basepoint of some finite coset action.
A section into the corresponding wreath product can then detect
triviality of the intersection with the conjugate.
-/

@[expose] public section

namespace ProCGroups.FreeProducts

open WreathProducts

universe u v w

variable {F : Type u} [Group F] [TopologicalSpace F]
    {A : Type v} [Group A] [TopologicalSpace A] {i : A →ₜ* F}
    {S : Type w} [MulAction F S] {s : S}

open ProC

private theorem eq_one_of_supportedLift (hs : ∀ a, i a • s = s)
    (ψ : F →ₜ* PermutationalWreathProduct F S F)
    (hp : ∀ g, (ψ g).right = g) (ht : ∀ a, ψ (i a) = supportedLift hs a)
    {x : F} (hx : x⁻¹ • s ≠ s) {a b : A} (h : i a * x = x * i b) :
    i a = 1 := by
  have hl : (i a)⁻¹ • s = s := by rw [← map_inv, hs]
  have he := congrArg (fun z ↦ (ψ z).left s) h
  rw [map_mul, map_mul, permutationalWreathProduct_mul_left_apply,
    permutationalWreathProduct_mul_left_apply, hp, hp, hl, ht, ht,
    supportedLift_base, supportedLift_off hs b hx, mul_one] at he
  exact mul_right_cancel (he.trans (one_mul _).symm)

variable {C : FiniteGroupClass.{u}} [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] [CompactSpace A]

/-- A compact factor is malnormal if each of its lifts to a split
extension in the pro-`C` category extends to a section. -/
theorem isMalnormal_of_lifting_sections (hC : C.Formation) (he : C.ExtensionClosed)
    (hF : HasOpenNormalBasisInClass C F)
    (hl : ∀ {K : Type u} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
      [CompactSpace K] [T2Space K] [TotallyDisconnectedSpace K],
      HasOpenNormalBasisInClass C K → ∀ (π : K →ₜ* F) (j : F →ₜ* K) (f : A →ₜ* K),
        π.comp j = ContinuousMonoidHom.id F → π.comp f = i →
          ∃ ψ : F →ₜ* K, π.comp ψ = ContinuousMonoidHom.id F ∧ ψ.comp i = f) :
    IsMalnormal i.toMonoidHom.range := by
  apply IsMalnormal.of_equation
  rintro x hx _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ h
  obtain ⟨U, ho, hu, hxu⟩ : ∃ U : Subgroup F, IsOpen (U : Set F) ∧
      i.toMonoidHom.range ≤ U ∧ x ∉ U := by
    let H : ClosedSubgroup F := ⟨i.toMonoidHom.range, (isCompact_range i.continuous).isClosed⟩
    by_contra! hn
    apply hx
    exact (closedSubgroup_eq_sInf_open H).ge
      (Subgroup.mem_sInf.mpr fun U hU ↦ hn U hU.1 hU.2)
  let t : F ⧸ U := QuotientGroup.mk (1 : F)
  let : DiscreteTopology (F ⧸ U) := QuotientGroup.discreteTopology ho
  have hs (a) : i a • t = t :=
    MulAction.mem_stabilizer_iff.mp ((MulAction.stabilizer_quotient U).ge (hu ⟨a, rfl⟩))
  have hx' : x⁻¹ • t ≠ t := fun e ↦ hxu (U.inv_mem_iff.mp
    ((MulAction.stabilizer_quotient U).le (MulAction.mem_stabilizer_iff.mpr e)))
  let W := PermutationalWreathProduct F (F ⧸ U) F
  have hw : HasOpenNormalBasisInClass C W :=
    hasOpenNormalBasisInClass_permutationalWreathProduct hC C.isomClosed he hF hF
  let π : W →ₜ* F := permutationalWreathProductRightContinuousHom
  let j : F →ₜ* W := permutationalWreathProductInrContinuousHom
  obtain ⟨ψ, hp, hf⟩ := hl hw π j (supportedLift hs) (by ext g; rfl) (by ext a; rfl)
  exact eq_one_of_supportedLift hs ψ (DFunLike.congr_fun hp) (DFunLike.congr_fun hf) hx' h

end ProCGroups.FreeProducts
