/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.ArithmeticMixedCongr
public import Nyll.ProCGroups.Abelian.FirstCoverCovariance
public import Nyll.ProCGroups.Topologies.Conjugation
public import Mathlib.Tactic.Group

/-!
# Arbitrary normal-cover transport under a full arithmetic isomorphism

A full marked isomorphism restricts to any matching normal subgroups. Its
mixed and full first quotients retain the original representatives and the
ambient conjugation action. There is no geometric derived-kernel bound on
the cover. Native deck-point corrections therefore give an inner commuting
square on the full first quotients of these arbitrary covers.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.Abelian.MixedAbelianProSigma

universe u v

variable {P Q : Type u}
  [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [T2Space P]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q]
  {Γ : Type v} [Group Γ] [TopologicalSpace Γ] [T2Space Γ]
  (πP : P →ₜ* Γ) (πQ : Q →ₜ* Γ) (e : P ≃ₜ* Q)
  (he : ∀ g, πQ (e g) = πP g)
  (N : Subgroup P) (M : Subgroup Q)
  (hmem : ∀ g, g ∈ N ↔ e g ∈ M)

/-- The arithmetic marking restricted to the original cover subgroup. -/
abbrev fullCoverProjection {G : Type*} [Group G] [TopologicalSpace G]
    (π : G →ₜ* Γ) (H : Subgroup G) : H →ₜ* Γ :=
  π.comp (ContinuousMonoidHom.subtype H)

omit [IsTopologicalGroup P] [T2Space P] [IsTopologicalGroup Q] [T2Space Q] [T2Space Γ] in
include he in
/-- The restriction of the full marked isomorphism identifies the actual
geometric kernels inside the two original covering groups. -/
theorem fullCover_geometricKernel_map :
    (fullCoverProjection πP N).toMonoidHom.ker.map
        (subgroupEquivOfMem e N M hmem).toMulEquiv.toMonoidHom =
      (fullCoverProjection πQ M).toMonoidHom.ker := by
  let r := subgroupEquivOfMem e N M hmem
  have hr (x : N) : fullCoverProjection πQ M (r x) = fullCoverProjection πP N x :=
    he x.val
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (hr x).trans hx
  · intro hy
    refine ⟨r.symm y, ?_, r.apply_symm_apply y⟩
    change fullCoverProjection πP N (r.symm y) = 1
    rw [← hr, r.apply_symm_apply]
    exact hy

variable [CompactSpace N] [CompactSpace M]

/-- Closed arithmetic kernels in compact covering groups are compact. -/
local instance fullCoverArithmeticKernelCompact
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    (π : G →ₜ* Γ) : CompactSpace π.toMonoidHom.ker :=
  (ContinuousMonoidHom.isClosed_ker π).isClosedEmbedding_subtypeVal.compactSpace

/-- The mixed transport of an arbitrary original cover under a full marked
isomorphism, without a derived-kernel containment assumption. -/
def fullCoverMixedTransport (sigma : Set ℕ) :
    ArithmeticQuotient sigma (fullCoverProjection πP N).toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma (fullCoverProjection πQ M).toMonoidHom.ker :=
  arithmeticCongr sigma _ _ (subgroupEquivOfMem e N M hmem)
    (fullCover_geometricKernel_map πP πQ e he N M hmem)

omit [T2Space P] [T2Space Q] in
/-- Mixed transport retains the full original covering representative. -/
@[simp] theorem fullCoverMixedTransport_apply_mk (sigma : Set ℕ) (x : N) :
    fullCoverMixedTransport πP πQ e he N M hmem sigma
        (arithmeticMk sigma (fullCoverProjection πP N).toMonoidHom.ker x) =
      arithmeticMk sigma (fullCoverProjection πQ M).toMonoidHom.ker
        (subgroupEquivOfMem e N M hmem x) := rfl

omit [T2Space P] [T2Space Q] in
/-- The actual arithmetic label is unchanged after restricting to an arbitrary cover. -/
theorem fullCoverMixedTransport_over_base (sigma : Set ℕ)
    (z : ArithmeticQuotient sigma (fullCoverProjection πP N).toMonoidHom.ker) :
    arithmeticProjection sigma (fullCoverProjection πQ M)
        (fullCoverMixedTransport πP πQ e he N M hmem sigma z) =
      arithmeticProjection sigma (fullCoverProjection πP N) z :=
  arithmeticCongr_over_base sigma _ _ (subgroupEquivOfMem e N M hmem)
    (fullCover_geometricKernel_map πP πQ e he N M hmem) (fun x => he x.val) z

/-- The first map intrinsic to the mixed cover transport. -/
def fullCoverFirstTransport (sigma : Set ℕ) :
    ArithmeticFirstQuotient (fullCoverProjection πP N).toMonoidHom.ker ≃ₜ*
      ArithmeticFirstQuotient (fullCoverProjection πQ M).toMonoidHom.ker :=
  firstEquivOfMarked sigma _ _ (fullCoverMixedTransport πP πQ e he N M hmem sigma)
    (fullCoverMixedTransport_over_base πP πQ e he N M hmem sigma)

/-- The characteristic first map carries the same original full-group representatives. -/
@[simp] theorem fullCoverFirstTransport_apply_mk (sigma : Set ℕ) (x : N) :
    fullCoverFirstTransport πP πQ e he N M hmem sigma
        (arithmeticFirstMk (fullCoverProjection πP N).toMonoidHom.ker x) =
      arithmeticFirstMk (fullCoverProjection πQ M).toMonoidHom.ker
        (subgroupEquivOfMem e N M hmem x) := by
  change firstEquivOfMarked sigma _ _ _ _
      (firstProjection _ sigma (arithmeticMk sigma _ x)) = _
  rw [firstEquivOfMarked_firstProjection, fullCoverMixedTransport_apply_mk]
  rfl

variable [N.Normal] [M.Normal]

omit [IsTopologicalGroup P] [T2Space P] [IsTopologicalGroup Q] [T2Space Q]
  [CompactSpace N] [CompactSpace M] in
/-- Restriction of the full group map intertwines actual ambient conjugation. -/
theorem fullCoverEquiv_conjNormal (g : P) (x : N) :
    subgroupEquivOfMem e N M hmem (MulAut.conjNormal g x) =
      MulAut.conjNormal (e g) (subgroupEquivOfMem e N M hmem x) := by
  apply Subtype.ext
  change e (g * x.val * g⁻¹) = e g * e x.val * (e g)⁻¹
  simp only [map_mul, map_inv]

/-- Ambient deck conjugation is transported by the characteristic first map
with the full ambient label, rather than just its solvable quotient. -/
theorem fullCoverFirstTransport_conjugation_mk (sigma : Set ℕ) (g : P) (x : N) :
    fullCoverFirstTransport πP πQ e he N M hmem sigma
        (arithmeticFirstMk (fullCoverProjection πP N).toMonoidHom.ker
          (MulAut.conjNormal g x)) =
      arithmeticFirstMk (fullCoverProjection πQ M).toMonoidHom.ker
        (MulAut.conjNormal (e g) (subgroupEquivOfMem e N M hmem x)) := by
  rw [fullCoverFirstTransport_apply_mk, fullCoverEquiv_conjNormal]

/-- Native deck-point corrections and a first-inner realization of the full
cover transport yield the inner commuting square needed by scheme rigidity. -/
theorem fullCoverFirstTransport_inner_deck_square (sigma : Set ℕ) (g : P)
    (dP : MulAut (ArithmeticFirstQuotient (fullCoverProjection πP N).toMonoidHom.ker))
    (dQ : MulAut (ArithmeticFirstQuotient (fullCoverProjection πQ M).toMonoidHom.ker))
    (δP : ArithmeticFirstQuotient (fullCoverProjection πP N).toMonoidHom.ker)
    (δQ : ArithmeticFirstQuotient (fullCoverProjection πQ M).toMonoidHom.ker)
    (hdP : ∀ x : N,
      dP (arithmeticFirstMk (fullCoverProjection πP N).toMonoidHom.ker x) =
        δP * arithmeticFirstMk (fullCoverProjection πP N).toMonoidHom.ker
          (MulAut.conjNormal g x) * δP⁻¹)
    (hdQ : ∀ y : M,
      dQ (arithmeticFirstMk (fullCoverProjection πQ M).toMonoidHom.ker y) =
        δQ * arithmeticFirstMk (fullCoverProjection πQ M).toMonoidHom.ker
          (MulAut.conjNormal (e g) y) * δQ⁻¹)
    (R : ArithmeticFirstQuotient (fullCoverProjection πP N).toMonoidHom.ker ≃*
      ArithmeticFirstQuotient (fullCoverProjection πQ M).toMonoidHom.ker)
    (cR : ArithmeticFirstQuotient (fullCoverProjection πQ M).toMonoidHom.ker)
    (hR : ∀ z, R z = cR * fullCoverFirstTransport πP πQ e he N M hmem sigma z * cR⁻¹) :
    ∃ δ, ∀ z, dQ (R z) = δ * R (dP z) * δ⁻¹ := by
  let E := fullCoverFirstTransport πP πQ e he N M hmem sigma
  have hcore (z) : E (dP z) = E δP * δQ⁻¹ * dQ (E z) * δQ * (E δP)⁻¹ := by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective
      (arithmeticFirstKernel (fullCoverProjection πP N).toMonoidHom.ker) z
    have hx := fullCoverFirstTransport_apply_mk πP πQ e he N M hmem sigma x
    have hc := fullCoverFirstTransport_conjugation_mk πP πQ e he N M hmem sigma g x
    change E (dP (arithmeticFirstMk _ x)) =
      E δP * δQ⁻¹ * dQ (E (arithmeticFirstMk _ x)) * δQ * (E δP)⁻¹
    rw [hdP, map_mul, map_mul, map_inv]
    change E δP * E _ * (E δP)⁻¹ = _
    rw [show E (arithmeticFirstMk _ (MulAut.conjNormal g x)) = _ from hc,
      show E (arithmeticFirstMk _ x) = _ from hx, hdQ]
    group
  refine ⟨(dQ cR * δQ) * (cR * E δP)⁻¹, ?_⟩
  intro z
  rw [hR z, map_mul, map_mul, map_inv, hR (dP z)]
  change dQ cR * dQ (E z) * (dQ cR)⁻¹ = _
  rw [hcore z]
  group

end ProCGroups.Abelian.MixedAbelianProSigma
