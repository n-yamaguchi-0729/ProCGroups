/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.SetTheory.Cardinal.Finite

/-! # Presentations of a torsion subgroup -/

@[expose] public section

namespace ProCGroups.Abelian

open Submodule Function

/-- A group identified with the (n)-torsion of an ambient additive group. -/
abbrev TorsionPresentation (M : Type*) [AddCommGroup M] (n : ℕ)
    (V : Type*) [AddCommGroup V] :=
  V ≃+ torsionBy ℤ M (n : ℤ)

namespace TorsionPresentation

variable {M : Type*} [AddCommGroup M] {n : ℕ} {V : Type*} [AddCommGroup V]

/-- An injective map with image the (n)-torsion induces a presentation. -/
noncomputable def mk (ι : V →+ M) (hι : Injective ι)
    (hιr : ∀ x : M, x ∈ ι.range ↔ (n : ℤ) • x = 0) :
    TorsionPresentation M n V :=
  let T := (torsionBy ℤ M (n : ℤ)).toAddSubgroup
  have hrange : ι.range = T :=
    SetLike.ext fun x ↦ (hιr x).trans (mem_torsionBy_iff _ _).symm
  (AddMonoidHom.ofInjective hι).trans (AddEquiv.addSubgroupCongr hrange)

/-- The additive equivalence to the torsion subgroup. -/
def addEquiv (P : TorsionPresentation M n V) : V ≃+ torsionBy ℤ M (n : ℤ) := P

/-- The inclusion of the presented group into the ambient group. -/
def ι (P : TorsionPresentation M n V) : V →+ M :=
  (torsionBy ℤ M (n : ℤ)).subtype.toAddMonoidHom.comp P.toAddMonoidHom

@[simp] theorem ι_mk (f : V →+ M) (hf : Injective f)
    (hrange : ∀ x : M, x ∈ f.range ↔ (n : ℤ) • x = 0) :
    (mk f hf hrange : TorsionPresentation M n V).ι = f := rfl

theorem hι (P : TorsionPresentation M n V) : Injective P.ι :=
  Subtype.val_injective.comp P.injective

theorem mem_torsionBy (P : TorsionPresentation M n V) (v : V) :
    P.ι v ∈ torsionBy ℤ M (n : ℤ) :=
  (P v).property

theorem hιr (P : TorsionPresentation M n V) (x : M) :
    x ∈ P.ι.range ↔ (n : ℤ) • x = 0 := by
  constructor
  · rintro ⟨v, rfl⟩
    exact (mem_torsionBy_iff _ _).mp (P.mem_torsionBy v)
  · intro hx
    let t : torsionBy ℤ M (n : ℤ) := ⟨x, (mem_torsionBy_iff _ _).mpr hx⟩
    exact ⟨P.symm t, congrArg Subtype.val (P.apply_symm_apply t)⟩

theorem nsmul_ι (P : TorsionPresentation M n V) (v : V) : n • P.ι v = 0 := by
  exact (natCast_zsmul (P.ι v) n) ▸ (mem_torsionBy_iff _ _).mp (P.mem_torsionBy v)

theorem nsmul_self (P : TorsionPresentation M n V) (v : V) : n • v = 0 := by
  apply P.injective
  rw [map_nsmul, map_zero]
  exact Subtype.ext (P.nsmul_ι v)

theorem exists_eq (P : TorsionPresentation M n V) {x : M} (hx : n • x = 0) : ∃ v, P.ι v = x :=
  (P.hιr x).mpr ((natCast_zsmul x n).trans hx)

/-- The underlying equivalence between the presentation and the torsion subgroup. -/
def equiv (P : TorsionPresentation M n V) : V ≃ torsionBy ℤ M (n : ℤ) :=
  P.toEquiv

theorem natCard_eq (P : TorsionPresentation M n V) :
    Nat.card V = Nat.card (torsionBy ℤ M (n : ℤ)) :=
  Nat.card_congr P.toEquiv

variable (M) in
/-- The torsion subgroup presents itself by the identity. -/
def self (n : ℕ) : TorsionPresentation M n (torsionBy ℤ M (n : ℤ)) :=
  AddEquiv.refl _

end TorsionPresentation

end ProCGroups.Abelian
