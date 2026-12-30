/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Clopen
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Topology.Constructions.SumProd

/-!
# Collapsing a slice to a basepoint

The space indexing conjugates of the letters in the second summand
of a pointed coproduct is the product with its basepoint slice collapsed.
-/

@[expose] public section

namespace ProCGroups

/-- The pointed space obtained by collapsing the whole slice over `y₀`. -/
def CollapsedProduct (G : Type*) {Y : Type*} (y₀ : Y) :=
  Quot (fun p q : G × Y ↦ p.2 = y₀ ∧ q.2 = y₀)

namespace CollapsedProduct

open Set

variable {G Y : Type*} (y₀ : Y)

/-- Regard a pair as a point of the collapsed product. -/
def mk (p : G × Y) : CollapsedProduct G y₀ := Quot.mk _ p

/-- The point represented by any element of the basepoint slice. -/
def base (G : Type*) [One G] {Y : Type*} (y₀ : Y) : CollapsedProduct G y₀ :=
  mk y₀ (1, y₀)

/-- Every point on the distinguished slice is identified with the basepoint. -/
theorem mk_base [One G] (g : G) : mk y₀ (g, y₀) = base G y₀ :=
  Quot.sound ⟨rfl, rfl⟩

/-- The quotient map is onto. -/
theorem surjective_mk : Function.Surjective (mk (G := G) y₀) := Quot.exists_rep

/-- Descent of maps that are constant on the collapsed slice. -/
def lift {T : Type*} (f : G × Y → T) (hf : ∀ g h, f (g, y₀) = f (h, y₀)) :
    CollapsedProduct G y₀ → T :=
  Quot.lift f (by
    rintro ⟨g, a⟩ ⟨h, b⟩ ⟨ha, hb⟩
    change a = y₀ at ha
    change b = y₀ at hb
    rw [ha, hb, hf])

/-- Evaluation of a descended map. -/
theorem lift_mk {T : Type*} (f : G × Y → T) (hf : ∀ g h, f (g, y₀) = f (h, y₀))
    (p : G × Y) : lift y₀ f hf (mk y₀ p) = f p := rfl

/-- The only extra equalities are those inside the collapsed slice. -/
theorem mk_eq_mk_iff (p q : G × Y) :
    mk y₀ p = mk y₀ q ↔ p = q ∨ p.2 = y₀ ∧ q.2 = y₀ := by
  refine ⟨fun he ↦ ?_, fun h ↦ h.elim (congrArg _) (fun e ↦ Quot.sound e)⟩
  let P (r : G × Y) := p = r ∨ p.2 = y₀ ∧ r.2 = y₀
  have hb (g h : G) : P (g, y₀) = P (h, y₀) := by
    apply propext
    exact ⟨fun e ↦ .inr ⟨e.elim (fun hp ↦ congrArg Prod.snd hp) And.left, rfl⟩,
      fun e ↦ .inr ⟨e.elim (fun hp ↦ congrArg Prod.snd hp) And.left, rfl⟩⟩
  exact (congrArg (lift y₀ P hb) he).mp (.inl rfl : P p)

variable [TopologicalSpace G] [TopologicalSpace Y]

instance : TopologicalSpace (CollapsedProduct G y₀) :=
  inferInstanceAs (TopologicalSpace (Quot (fun p q : G × Y ↦ p.2 = y₀ ∧ q.2 = y₀)))

/-- The projection endows the collapsed product with the quotient topology. -/
theorem isQuotientMap_mk : Topology.IsQuotientMap (mk (G := G) y₀) :=
  isQuotientMap_quot_mk

/-- Continuity on the original product suffices for descent. -/
theorem continuous_lift {T : Type*} [TopologicalSpace T]
    {f : G × Y → T} (hf : ∀ g h, f (g, y₀) = f (h, y₀)) (hc : Continuous f) :
    Continuous (lift y₀ f hf) :=
  (isQuotientMap_mk y₀).continuous_iff.mpr hc

instance [CompactSpace G] [CompactSpace Y] : CompactSpace (CollapsedProduct G y₀) :=
  Quot.compactSpace

/-- A collapsed product of profinite spaces is again totally separated. -/
instance [TotallySeparatedSpace G] [TotallySeparatedSpace Y] :
    TotallySeparatedSpace (CollapsedProduct G y₀) := by
  apply totallySeparatedSpace_iff_exists_isClopen.mpr
  intro a b hab
  obtain ⟨⟨g, x⟩, rfl⟩ := surjective_mk y₀ a
  obtain ⟨⟨h, y⟩, rfl⟩ := surjective_mk y₀ b
  by_cases hxy : x = y
  · subst y
    have hg : g ≠ h := fun e ↦ hab (by rw [e])
    have hx : x ≠ y₀ := fun e ↦ hab (Quot.sound ⟨e, e⟩)
    obtain ⟨U, hu, hgu, hhu⟩ := exists_isClopen_of_totally_separated hg
    obtain ⟨V, hv, hxv, hb⟩ := exists_isClopen_of_totally_separated hx
    have hc (r s : G) : ((r, y₀) ∈ U ×ˢ V) = ((s, y₀) ∈ U ×ˢ V) :=
      propext ⟨fun e ↦ (hb e.2).elim, fun e ↦ (hb e.2).elim⟩
    let W : Set (CollapsedProduct G y₀) :=
      {a | lift y₀ (fun p : G × Y ↦ p ∈ U ×ˢ V) hc a}
    exact ⟨W, (isQuotientMap_mk y₀).isClopen_preimage.mp (hu.prod hv),
      ⟨hgu, hxv⟩, fun e ↦ hhu e.1⟩
  · obtain ⟨V, hv, hx, hy⟩ := exists_isClopen_of_totally_separated hxy
    let π := lift y₀ (Prod.snd : G × Y → Y) (fun _ _ ↦ rfl)
    exact ⟨π ⁻¹' V, hv.preimage (continuous_lift y₀ _ continuous_snd), hx, hy⟩

end CollapsedProduct

end ProCGroups
