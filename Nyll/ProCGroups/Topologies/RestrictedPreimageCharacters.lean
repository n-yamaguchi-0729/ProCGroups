/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Topologies.QuotientMaps

/-!
# Original characters after restriction to an open covering subgroup

A subgroup preimage in the original group is identified with the same preimage in an actual
covering group. Kernel annihilation for original closed subgroup characters therefore passes
to every relative quotient.
-/

@[expose] public section

noncomputable section

open ProCGroups

namespace ProCGroups.ContinuousMonoidHom

universe u v w t

variable {G : Type u} {H : Type v} {J : Type w}
  [Group G] [Group H] [Group J]
  [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace J]

/-- Both sides are the original preimage of the same subgroup, with the
original covering equivalence retained. No normality is needed. -/
def restrictedPreimageEquiv
    (f : G →ₜ* H) (U : Subgroup H) (e : J ≃ₜ* U.comap f.toMonoidHom)
    (N : Subgroup U) :
    let q := (restrictPreimage f U).comp (e : J →ₜ* U.comap f.toMonoidHom)
    N.comap q.toMonoidHom ≃ₜ* (N.map U.subtype).comap f.toMonoidHom := by
  intro q
  let k : (N.map U.subtype).comap f.toMonoidHom → U.comap f.toMonoidHom := fun x =>
    ⟨x.val, by
      obtain ⟨n, _, hn⟩ := x.property
      change f x.val ∈ U
      have hn' : n.val = f x.val := hn
      exact hn' ▸ n.property⟩
  have hk : Continuous k := continuous_subtype_val.subtype_mk _
  have hmem (x : (N.map U.subtype).comap f.toMonoidHom) :
      e.symm (k x) ∈ N.comap q.toMonoidHom := by
    obtain ⟨n, hn, hnx⟩ := x.property
    have hqn : q (e.symm (k x)) = n := by
      apply Subtype.ext
      change f (e (e.symm (k x))).val = n.val
      rw [e.apply_symm_apply]
      exact hnx.symm
    change q (e.symm (k x)) ∈ N
    rw [hqn]
    exact hn
  exact
    { toFun := fun x => ⟨(e x.val).val, ⟨q x.val, x.property, rfl⟩⟩
      invFun := fun x => ⟨e.symm (k x), hmem x⟩
      left_inv := fun x => by
        apply Subtype.ext
        change e.symm (e x.val) = x.val
        exact e.symm_apply_apply x.val
      right_inv := fun x => by
        apply Subtype.ext
        change (e (e.symm (k x))).val = x.val
        rw [e.apply_symm_apply]
      map_mul' := fun x y => by
        apply Subtype.ext
        change (e (x.val * y.val)).val = (e x.val).val * (e y.val).val
        exact congrArg (fun z : U.comap f.toMonoidHom => z.val) (e.map_mul x.val y.val)
      continuous_toFun :=
        ((e.continuous.comp continuous_subtype_val).subtype_val).subtype_mk _
      continuous_invFun := (e.symm.continuous.comp hk).subtype_mk hmem }

/-- The equivalence has the original underlying group element. -/
theorem restrictedPreimageEquiv_coe
    (f : G →ₜ* H) (U : Subgroup H) (e : J ≃ₜ* U.comap f.toMonoidHom)
    (N : Subgroup U)
    (x : N.comap ((restrictPreimage f U).comp
      (e : J →ₜ* U.comap f.toMonoidHom)).toMonoidHom) :
    (restrictedPreimageEquiv f U e N x).val = (e x.val).val := rfl

/-- Kernel annihilation on original closed preimages passes to the actual
covering group and all its closed relative subgroup preimages. -/
theorem restricted_character_kernel_of_original
    [T2Space H]
    (f : G →ₜ* H) (U : Subgroup H) [CompactSpace U]
    (e : J ≃ₜ* U.comap f.toMonoidHom)
    {B : Type t} [Group B] [TopologicalSpace B]
    (hkill : ∀ (L : Subgroup H), IsClosed (L : Set H) →
      ∀ ψ : L.comap f.toMonoidHom →ₜ* B,
        (restrictPreimage f L).toMonoidHom.ker ≤ ψ.toMonoidHom.ker)
    (N : Subgroup U) (hN : IsClosed (N : Set U)) :
    let q := (restrictPreimage f U).comp (e : J →ₜ* U.comap f.toMonoidHom)
    ∀ χ : N.comap q.toMonoidHom →ₜ* B,
      (restrictPreimage q N).toMonoidHom.ker ≤ χ.toMonoidHom.ker := by
  intro q χ
  let L := N.map U.subtype
  have hL : IsClosed (L : Set H) := by
    change IsClosed (Subtype.val '' (N : Set U))
    exact continuous_subtype_val.isClosedMap _ hN
  let eP := restrictedPreimageEquiv f U e N
  let φ : L.comap f.toMonoidHom →ₜ* B :=
    χ.comp (eP.symm : L.comap f.toMonoidHom →ₜ* N.comap q.toMonoidHom)
  intro x hx
  have he : f (e x.val).val = 1 :=
    congrArg (fun y : N => y.val.val) hx
  have hpx : eP x ∈ (restrictPreimage f L).toMonoidHom.ker := by
    apply Subtype.ext
    exact he
  have hφ := hkill L hL φ hpx
  change χ (eP.symm (eP x)) = 1 at hφ
  rw [eP.symm_apply_apply] at hφ
  exact hφ

end ProCGroups.ContinuousMonoidHom
