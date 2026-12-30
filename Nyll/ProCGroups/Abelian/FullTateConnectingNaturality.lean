/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.FullTateConnecting
public import Nyll.ProCGroups.Abelian.FullTateTorsionTransport

/-!
# Naturality of the integral connecting isomorphism

Comparisons are given only on full Tate modules. Their actions on the
actual fixed points and the finite coinvariants agree under the integral
connecting maps, even when the kernel order is divisible by the residue
characteristic.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.FullTateModule

variable {M N : Type*} [AddCommGroup M] [AddCommGroup N]
variable (f : M →+ M) (g : N →+ N)
variable (E : FullTateModule M →+ FullTateModule N)
variable (hE : ∀ x, E (map f x) = map g (E x))

/-- The comparison at the quotient by the image of the endomorphism. -/
def cokernelMap (h : ∀ x, E (map f x) = map g (E x)) :
    FullTateModule M ⧸ (map f).range →+ FullTateModule N ⧸ (map g).range :=
  QuotientAddGroup.map (map f).range (map g).range E (by
    rintro _ ⟨x, rfl⟩
    exact ⟨E x, (h x).symm⟩)

/-- On representatives the comparison is the given Tate map. -/
theorem cokernelMap_mk (x : FullTateModule M) :
    cokernelMap f g E hE (QuotientAddGroup.mk' (map f).range x) =
      QuotientAddGroup.mk' (map g).range (E x) := rfl

/-- An equivariant Tate equivalence induces an equivalence on the finite
quotients, with inverse induced by the inverse Tate equivalence. -/
def cokernelEquiv (e : FullTateModule M ≃+ FullTateModule N)
    (he : ∀ x, e (map f x) = map g (e x)) :
    FullTateModule M ⧸ (map f).range ≃+ FullTateModule N ⧸ (map g).range := by
  have hi (x : FullTateModule N) : e.symm (map g x) = map f (e.symm x) := by
    apply e.injective
    rw [e.apply_symm_apply, he, e.apply_symm_apply]
  refine
    { toFun := cokernelMap f g e.toAddMonoidHom he
      invFun := cokernelMap g f e.symm.toAddMonoidHom hi
      left_inv := ?_
      right_inv := ?_
      map_add' := (cokernelMap f g e.toAddMonoidHom he).map_add }
  · intro z
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective (map f).range z
    exact congrArg (QuotientAddGroup.mk' (map f).range) (e.symm_apply_apply x)
  · intro z
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective (map g).range z
    exact congrArg (QuotientAddGroup.mk' (map g).range) (e.apply_symm_apply x)

variable (htor : ∀ z : M, ∃ m : ℕ+, (m : ℕ) • z = 0)
variable (hdiv : ∀ m : ℕ, m ≠ 0 → Function.Surjective (fun x : M => m • x))

/-- Restriction of the Tate-induced torsion transport to the kernel. -/
def kernelMap (h : ∀ x, E (map f x) = map g (E x)) : f.ker →+ g.ker :=
  ((torsionMap htor hdiv E).comp f.ker.subtype).codRestrict g.ker (by
    intro z
    change g (torsionMap htor hdiv E z.val) = 0
    rw [← torsionMap_commutes htor hdiv E f g h, AddMonoidHom.mem_ker.mp z.property, map_zero])

variable [Finite f.ker] [Finite g.ker]
variable [∀ n : ℕ+, Finite (torsionLevel M n)] [∀ n : ℕ+, Finite (torsionLevel N n)]
variable (hdiv' : ∀ m : ℕ, m ≠ 0 → Function.Surjective (fun x : N => m • x))

/-- The connecting isomorphism is natural for comparisons on integral
Tate modules. No lift of the comparison to an algebraic morphism is used. -/
theorem connectingEquiv_natural (z : f.ker) :
    cokernelMap f g E hE (connectingEquiv f hdiv z) =
      connectingEquiv g hdiv' (kernelMap f g E htor hdiv hE z) := by
  obtain ⟨m, u, hu⟩ := exists_evaluation_eq_of_torsion htor hdiv z.val
  have hz : evaluation M m (map f u) = 0 := by
    rw [evaluation_map, hu]
    exact z.property
  obtain ⟨v, hv⟩ := exists_nsmul_eq_of_evaluation_eq_zero m _ hz
  rw [connectingEquiv_apply f hdiv z m u v hu hv.symm, cokernelMap_mk]
  symm
  apply connectingEquiv_apply g hdiv' _ m (E u) (E v)
  · change evaluation N m (E u) = torsionMap htor hdiv E z.val
    rw [← hu, torsionMap_evaluation]
  · rw [← hE, ← hv, map_nsmul]

end ProCGroups.FullTateModule
