/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Profinite.SylowConjugation

/-!
# Weak and strong closure in fusion

Both conditions are preserved by continuous epimorphisms when the
intermediate group is Sylow. Here conjugation is written on the left.
-/

@[expose] public section

namespace ProCGroups

open _root_.Subgroup ProC ProC.OpenNormalSubgroup FiniteGroupClass

variable {G : Type*} [Group G] {S W : Subgroup G}

/-- The only conjugate of `W` contained in `S` is `W` itself. -/
def IsWeaklyClosedIn (W S : Subgroup G) : Prop :=
  W ≤ S ∧ ∀ g : G, W.map (MulAut.conj g).toMonoidHom ≤ S →
    W.map (MulAut.conj g).toMonoidHom = W

/-- Any element of `W` which is conjugated into `S` lands in `W`. -/
def IsStronglyClosedIn (W S : Subgroup G) : Prop :=
  W ≤ S ∧ ∀ g : G, W.map (MulAut.conj g).toMonoidHom ⊓ S ≤ W

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [TotallyDisconnectedSpace G] {p : ℕ} [Fact p.Prime]
  {Q : Type*} [Group Q] [TopologicalSpace Q] [T2Space Q]

private theorem proP_conjugate (hs : IsProfiniteSylow p S) (hw : W ≤ S) (g : G) :
    HasOpenNormalBasisInClass (pGroup p) (W.map (MulAut.conj g).toMonoidHom) := by
  have h : IsProfiniteSylow p (S.map (MulAut.conj g).toMonoidHom) :=
    hs.map (show G →ₜ* G from
      ⟨(MulAut.conj g).toMonoidHom, IsTopologicalGroup.continuous_conj g⟩)
      (MulAut.conj g).surjective
  exact proP_of_le h.proP (map_mono hw)

/-- **Ribes–Zalesskii, Exercise 2.3.14(a).** Weak closure in a Sylow
subgroup passes to quotients. -/
theorem IsWeaklyClosedIn.map (h : IsWeaklyClosedIn W S) (hs : IsProfiniteSylow p S)
    (f : G →ₜ* Q) (hf : Function.Surjective f) :
    IsWeaklyClosedIn (W.map f.toMonoidHom) (S.map f.toMonoidHom) := by
  refine ⟨map_mono h.1, fun y hy ↦ ?_⟩
  obtain ⟨g, rfl⟩ := hf y
  obtain ⟨k, hk, hle⟩ := hs.exists_conjugate_le_of_map_le (proP_conjugate hs h.1 g) f
    ((map_conjugate W g f.toMonoidHom).le.trans hy)
  rw [map_conjugate_mul] at hle
  have he := congrArg (Subgroup.map f.toMonoidHom) (h.2 _ hle)
  rw [map_conjugate, map_mul, show f.toMonoidHom k = 1 from hk, one_mul] at he
  exact he

/-- **Ribes–Zalesskii, Exercise 2.3.14(a).** Strong closure passes to
quotients. Only the part of the conjugate which projects into the
image of the Sylow subgroup needs to be moved by a kernel element. -/
theorem IsStronglyClosedIn.map (h : IsStronglyClosedIn W S) (hs : IsProfiniteSylow p S)
    (f : G →ₜ* Q) (hf : Function.Surjective f) :
    IsStronglyClosedIn (W.map f.toMonoidHom) (S.map f.toMonoidHom) := by
  refine ⟨map_mono h.1, fun y ↦ ?_⟩
  obtain ⟨g, rfl⟩ := hf y
  let D := W.map (MulAut.conj g).toMonoidHom
  let T := D ⊓ (S.map f.toMonoidHom).comap f.toMonoidHom
  obtain ⟨k, hk, hle⟩ := hs.exists_conjugate_le_of_map_le
    (proP_of_le (proP_conjugate hs h.1 g) (show T ≤ D from inf_le_left))
    f (map_le_iff_le_comap.mpr inf_le_right)
  have ht : T.map (MulAut.conj k).toMonoidHom ≤ W := by
    apply le_trans _ (h.2 (k * g))
    rw [← map_conjugate_mul]
    exact le_inf (map_mono inf_le_left) hle
  rintro z ⟨hz, hz'⟩
  have hzD : z ∈ D.map f.toMonoidHom := by
    rw [show D = W.map (MulAut.conj g).toMonoidHom from rfl, map_conjugate]
    exact hz
  obtain ⟨x, hx, rfl⟩ := hzD
  refine ⟨k * x * k⁻¹, ht (mem_map_of_mem _ (show x ∈ T from ⟨hx, hz'⟩)), ?_⟩
  change f (k * x * k⁻¹) = f x
  rw [map_mul, map_mul, map_inv, hk, inv_one, one_mul, mul_one]

end ProCGroups
