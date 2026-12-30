/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ProCGroups.Abelian.NormalCharacterSpace
public import Mathlib.Algebra.Module.Submodule.Range
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Compactness.Compact

/-! # Eigencharacters of a normal subgroup under continuous quotients -/

@[expose] public section

universe u v w

open Function

namespace ProCGroups.Abelian.normalCharacterSpace

variable {G : Type u} {H : Type v} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H]
    {K : Type w} [Field K] [TopologicalSpace K] [IsTopologicalRing K]
    {D : Subgroup G} {E : Subgroup H} [D.Normal] [E.Normal]
    (q : G →ₜ* H) (hD : ∀ x : D, q x ∈ E) {a : H →* Kˣ}

/-- Conjugating in the normal subgroup commutes with mapping into the quotient. -/
theorem map_conjNormal (g : G) (x : D) :
    (⟨q (MulAut.conjNormal g x : D), hD _⟩ : E) =
      MulAut.conjNormal (q g) ⟨q x, hD x⟩ := by
  apply Subtype.ext
  change q (g * x.val * g⁻¹) = q g * q x * (q g)⁻¹
  rw [map_mul, map_mul, map_inv]

/-- Pull back the character and the specified conjugation weight together. -/
def pullback :
    normalCharacterSpace E a →ₗ[K] normalCharacterSpace D (a.comp q.toMonoidHom) where
  toFun f := by
    refine ⟨fun x : D ↦ f.val ⟨q x, hD x⟩,
      (continuous f).comp ((q.continuous.comp continuous_subtypeVal).subtype_mk hD), ?_, ?_⟩
    · intro x y
      have hm : (⟨q (x * y : D), hD _⟩ : E) = ⟨q x, hD x⟩ * ⟨q y, hD y⟩ :=
        Subtype.ext (map_mul q x.val y.val)
      dsimp only
      rw [hm, mul]
    · intro g x
      dsimp only
      rw [map_conjNormal q hD, conj]
      rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (hE : ∀ y : E, ∃ x : D, q x = y.val)

include hE

/-- Surjectivity on the specified subgroups suffices for injectivity on characters. -/
theorem pullback_injective :
    Injective (pullback q hD (a := a)) := by
  intro f g h
  apply Subtype.ext
  funext y
  obtain ⟨x, hx⟩ := hE y
  have hy : (⟨q x, hD x⟩ : E) = y := Subtype.ext hx
  rw [← hy]
  exact congrArg (fun z ↦ z.val x) h

/-- For compact source and Hausdorff target, a continuous character
descends with its scalar weight precisely when it kills the kernel. -/
theorem mem_range_pullback_iff [CompactSpace D] [T2Space H] (hq : Surjective q)
    (f : normalCharacterSpace D (a.comp q.toMonoidHom)) :
    f ∈ LinearMap.range (pullback q hD) ↔ ∀ x : D, q x = 1 → f.val x = 0 := by
  constructor
  · rintro ⟨g, rfl⟩ x hx
    exact (congrArg g.val (show (⟨q x, hD x⟩ : E) = 1 from Subtype.ext hx)).trans (one g)
  intro hf
  let p (x : D) : E := ⟨q x, hD x⟩
  have hp : Surjective p := by
    intro y
    obtain ⟨x, hx⟩ := hE y
    exact ⟨x, Subtype.ext hx⟩
  have hc : Continuous p := (q.continuous.comp continuous_subtypeVal).subtype_mk hD
  let g (y : E) := f.val (hp y).choose
  have he (x : D) : g (p x) = f.val x := by
    let z := (hp (p x)).choose
    have hz : q z = q x := congrArg Subtype.val (hp (p x)).choose_spec
    have hv : q ((z * x⁻¹ : D).val) = 1 := by
      change q (z.val * x.val⁻¹) = 1
      rw [map_mul, map_inv, hz, mul_inv_cancel]
    have h := hf (z * x⁻¹) hv
    rw [mul, inv, ← sub_eq_add_neg] at h
    exact sub_eq_zero.mp h
  have hg : g ∈ normalCharacterSpace E a := by
    refine ⟨(hc.isClosedMap.isQuotientMap hc hp).continuous_iff.mpr
      ((continuous f).congr fun x ↦ (he x).symm), ?_, ?_⟩
    · intro x y
      obtain ⟨x, rfl⟩ := hp x
      obtain ⟨y, rfl⟩ := hp y
      have h : p (x * y) = p x * p y := Subtype.ext (map_mul q x.val y.val)
      rw [← h, he, he, he, mul]
    intro t y
    obtain ⟨x, rfl⟩ := hp y
    obtain ⟨s, rfl⟩ := hq t
    have h : p (MulAut.conjNormal s x) = MulAut.conjNormal (q s) (p x) := map_conjNormal q hD s x
    rw [← h, he, he, conj]
    rfl
  exact ⟨⟨g, hg⟩, Subtype.ext (funext he)⟩

end ProCGroups.Abelian.normalCharacterSpace
