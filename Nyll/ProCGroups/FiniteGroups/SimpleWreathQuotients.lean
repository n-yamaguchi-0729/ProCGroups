/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGroups.SimpleProducts
public import Nyll.ProCGroups.WreathProducts

/-!
# Nonabelian simple quotients of wreath products

A coordinate subgroup of the base of a wreath product is subnormal. If a simple
quotient detects it, that coordinate must map onto the quotient. A translate
to a distinct coordinate then gives a second copy with commuting image.
-/

@[expose] public section

namespace ProCGroups.WreathProducts

open SemidirectProduct FiniteGroupClass

universe u v w z

variable {A : Type u} [Group A] {X : Type v} {B : Type w} [Group B] [MulAction B X]
  {T : Type z} [Group T] [IsSimpleGroup T]

/-- An epimorphism to a nonabelian simple group kills any base element
supported at one point moved by the acting group. -/
theorem map_inl_eq_one_of_moved {f : PermutationalWreathProduct A X B →* T}
    (hf : Function.Surjective f) (ht : ¬IsMulCommutative T)
    {i : X} {b : B} (hb : b • i ≠ i) {x : X → A} (hx : ∀ j, j ≠ i → x j = 1) :
    f (inl x) = 1 := by
  by_contra hne
  have hB : Function.Surjective (f.comp inl) := by
    let N := (inl : (X → A) →* PermutationalWreathProduct A X B).range
    have : N.Normal := by
      dsimp only [N]
      rw [range_inl_eq_ker_rightHom]
      infer_instance
    intro y
    obtain ⟨z, hz⟩ := surjective_restrict_of_simple N hf ⟨x, rfl⟩ hne y
    obtain ⟨w, hw⟩ := z.property
    exact ⟨w, (congrArg f hw).trans hz⟩
  let K := ⨅ j, ⨅ _ : j ≠ i, (Pi.evalMonoidHom (fun _ : X ↦ A) j).ker
  have : K.Normal := Subgroup.normal_iInf_normal fun _ ↦
    Subgroup.normal_iInf_normal fun _ ↦ inferInstance
  have hxK : x ∈ K := Subgroup.mem_iInf.mpr fun j ↦
    Subgroup.mem_iInf.mpr fun hj ↦ hx j hj
  have hk := surjective_restrict_of_simple K hB hxK hne
  apply ht
  rw [isMulCommutative_iff]
  intro y z
  obtain ⟨u, hu⟩ := hk y
  obtain ⟨v, hv⟩ := hk ((f (inr b))⁻¹ * z * f (inr b))
  change f (inl (u : X → A)) = y at hu
  change f (inl (v : X → A)) = _ at hv
  have hc : Commute (u : X → A) (mulAutArrow b (v : X → A)) := by
    apply funext
    intro j
    change u.val j * v.val (b⁻¹ • j) = v.val (b⁻¹ • j) * u.val j
    by_cases hj : j = i
    · subst j
      have hbi : b⁻¹ • i ≠ i := fun h ↦ hb (inv_smul_eq_iff.mp h).symm
      have hv' : v.val (b⁻¹ • i) = 1 :=
        Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp v.property _) hbi
      rw [hv', one_mul, mul_one]
    · have hu' : u.val j = 1 := Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp u.property _) hj
      rw [hu', one_mul, mul_one]
  have hm := (hc.map (inl : (X → A) →* PermutationalWreathProduct A X B)).map f
  rw [hu, inl_aut, map_mul, map_mul, map_inv, map_inv, hv, ← mul_assoc,
    mul_inv_cancel_left, mul_inv_cancel_right] at hm
  exact hm

end ProCGroups.WreathProducts
