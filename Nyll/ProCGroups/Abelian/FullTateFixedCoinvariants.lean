/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.FullTateConnecting
public import Nyll.ProCGroups.Abelian.FullTateCoinvariants

/-!
# From inertia coinvariants to arithmetic coinvariants

An endomorphism commuting with f and fixing its point kernel acts trivially
on the integral Tate cokernel of f. This identifies the closed subgroup of
all arithmetic differences after reduction, using only one lift of the
operator 1 + f. No continuity assumption on the family of residue actions
is needed.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.FullTateModule

variable {M N : Type*} [AddCommGroup M] [AddCommGroup N]
variable {I D : Type*}

/-- Enlarging a family of operators enlarges its closed difference subgroup. -/
theorem closedDifferences_mono (α : I → M →+ M) (σ : D → M →+ M)
    (h : ∀ i, ∃ d, α i = σ d) : closedDifferences α ≤ closedDifferences σ := by
  apply AddSubgroup.topologicalClosure_mono
  apply AddSubgroup.closure_mono
  rintro _ ⟨i, x, rfl⟩
  obtain ⟨d, hd⟩ := h i
  exact ⟨d, x, by rw [hd]⟩

variable (f : N →+ N) [Finite f.ker] [∀ n : ℕ+, Finite (torsionLevel N n)]
variable (hdiv : ∀ m : ℕ, m ≠ 0 → Function.Surjective (fun x : N => m • x))

include hdiv in
/-- Fixing the actual kernel pointwise forces triviality on the integral
cokernel, by using a common denominator for the two lifts. -/
theorem difference_mem_range_of_fixed_ker (g : N →+ N)
    (hg : ∀ x, f (g x) = g (f x)) (hfix : ∀ x, f x = 0 → g x = x)
    (x : FullTateModule N) : map g x - x ∈ (map f).range := by
  let m := kernelOrder f
  obtain ⟨u, hu⟩ := card_ker_nsmul_mem_range f hdiv x
  have hz : f (evaluation N m u) = 0 := by
    rw [← evaluation_map, hu, map_nsmul]
    exact evaluation_annihilated _ m
  have hv : map f (map g u) = (m : ℕ) • map g x := by
    have he : map f (map g u) = map g (map f u) := by
      apply ext
      intro n
      exact hg _
    rw [he, hu, map_nsmul]
  have he := quotient_eq_of_divisions f m m (map g u) u (map g x) x
    ((evaluation_map g u m).trans (hfix _ hz)) hv hu
  apply (QuotientAddGroup.eq_zero_iff (N := (map f).range) _).mp
  change QuotientAddGroup.mk' (map f).range (map g x - x) = 0
  rw [map_sub, he, sub_self]

variable (σ : D → M →+ M) (τ : D → N →+ N)
variable (r : FullTateModule M →+ FullTateModule N)

include hdiv in
/-- The closed arithmetic differences are precisely the inverse image of
the integral Frobenius-difference range. The input r is reduction, with
kernel contained in the differences by the inertia calculation. -/
theorem closedDifferences_eq_comap_of_fixed_ker
    (hr : Continuous r) (hs : Function.Surjective r) (hk : r.ker ≤ closedDifferences σ)
    (hστ : ∀ d x, r (map (σ d) x) = map (τ d) (r x))
    (hc : ∀ d x, f (τ d x) = τ d (f x)) (hfix : ∀ d x, f x = 0 → τ d x = x)
    (hlift : ∃ d, ∀ x, τ d x - x = f x) :
    closedDifferences σ = (map f).range.comap r := by
  apply le_antisymm
  · apply AddSubgroup.topologicalClosure_minimal
    · apply (AddSubgroup.closure_le _).mpr
      rintro _ ⟨d, x, rfl⟩
      change r (map (σ d) x - x) ∈ (map f).range
      rw [map_sub, hστ]
      exact difference_mem_range_of_fixed_ker f hdiv (τ d) (hc d) (hfix d) (r x)
    · exact (isCompact_range (continuous_map f)).isClosed.preimage hr
  · intro x hx
    obtain ⟨y, hy⟩ := hx
    obtain ⟨u, rfl⟩ := hs y
    obtain ⟨d, hd⟩ := hlift
    have hu : map (σ d) u - u ∈ closedDifferences σ :=
      AddSubgroup.le_topologicalClosure _ (AddSubgroup.subset_closure ⟨d, u, rfl⟩)
    have herr : x - (map (σ d) u - u) ∈ r.ker := by
      rw [AddMonoidHom.mem_ker, map_sub, map_sub, hστ, ← hy, sub_eq_zero]
      apply ext
      intro n
      rw [map_sub, evaluation_map, evaluation_map, hd]
    simpa only [sub_add_cancel] using (closedDifferences σ).add_mem (hk herr) hu

omit [Finite f.ker] [∀ n : ℕ+, Finite (torsionLevel N n)] in
/-- The resulting isomorphism evaluates on every original Tate representative. -/
theorem exists_coinvariantsEquiv_of_comap (hs : Function.Surjective r)
    (h : closedDifferences σ = (map f).range.comap r) :
    ∃ e : FullTateModule M ⧸ closedDifferences σ ≃+ FullTateModule N ⧸ (map f).range,
      ∀ x, e (QuotientAddGroup.mk' _ x) = QuotientAddGroup.mk' _ (r x) := by
  let q := QuotientAddGroup.mk' (map f).range
  have hk : closedDifferences σ = (q.comp r).ker := by
    rw [h]
    ext x
    exact (QuotientAddGroup.eq_zero_iff (N := (map f).range) (r x)).symm
  let e := (QuotientAddGroup.quotientAddEquivOfEq hk).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective (q.comp r)
      ((QuotientAddGroup.mk'_surjective (map f).range).comp hs))
  exact ⟨e, fun _ => rfl⟩

end ProCGroups.FullTateModule
