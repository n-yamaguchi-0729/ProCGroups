/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.CoprimeTorsion
public import Mathlib.Data.Nat.Factorization.Basic

/-! # Patching the two isogeny maps on actual full Tate coordinates -/

public section

noncomputable section

namespace ProCGroups.FullTateModule

variable {M N : Type*} [AddCommGroup M] [AddCommGroup N]

private def twoPart (n : ℕ+) : ℕ+ := ⟨ordProj[2] (n : ℕ), Nat.ordProj_pos n 2⟩

private def oddPart (n : ℕ+) : ℕ+ := ⟨ordCompl[2] (n : ℕ), Nat.ordCompl_pos 2 n.ne_zero⟩

private theorem twoPart_mul_oddPart (n : ℕ+) : twoPart n * oddPart n = n :=
  PNat.eq (Nat.ordProj_mul_ordCompl_eq_self n 2)

private theorem twoPart_mul (n m : ℕ+) : twoPart (n * m) = twoPart n * twoPart m :=
  PNat.eq (Nat.ordProj_mul 2 n.ne_zero m.ne_zero)

private theorem oddPart_mul (n m : ℕ+) : oddPart (n * m) = oddPart n * oddPart m :=
  PNat.eq (Nat.ordCompl_mul n m 2)

private theorem coprime_twoPart_oddPart (n : ℕ+) : ((twoPart n : ℕ)).Coprime (oddPart n) :=
  (Nat.coprime_ordCompl Nat.prime_two n.ne_zero).pow_left _

private theorem coprime_twoPart_three (n : ℕ+) : ((twoPart n : ℕ)).Coprime 3 :=
  (show Nat.Coprime 2 3 by decide).pow_left _

private theorem coprime_oddPart_two (n : ℕ+) : ((oddPart n : ℕ)).Coprime 2 :=
  (Nat.coprime_ordCompl Nat.prime_two n.ne_zero).symm

private def joinTorsion (M : Type*) [AddCommGroup M] {n a b : ℕ+} (h : a * b = n) :
    torsionLevel M a × torsionLevel M b →+ torsionLevel M n where
  toFun x := ⟨x.1.val + x.2.val, by
    change (n : ℕ) • (x.1.val + x.2.val) = 0
    rw [← h]
    exact (torsionLevelSum M a b x).property⟩
  map_zero' := Subtype.ext (zero_add 0)
  map_add' x y := Subtype.ext (add_add_add_comm x.1.val y.1.val x.2.val y.2.val)

private theorem joinTorsion_bijective (M : Type*) [AddCommGroup M] {n a b : ℕ+}
    (h : a * b = n) (hc : (a : ℕ).Coprime b) : Function.Bijective (joinTorsion M h) := by
  subst n
  exact torsionLevelSum_bijective M a b hc

private def joinLevel (M : Type*) [AddCommGroup M] (n : ℕ+) :
    torsionLevel M (twoPart n) × torsionLevel M (oddPart n) ≃+ torsionLevel M n :=
  AddEquiv.ofBijective (joinTorsion M (twoPart_mul_oddPart n))
    (joinTorsion_bijective M (twoPart_mul_oddPart n) (coprime_twoPart_oddPart n))

private theorem joinLevel_val (M : Type*) [AddCommGroup M] (n : ℕ+)
    (u : torsionLevel M (twoPart n)) (v : torsionLevel M (oddPart n)) :
    (joinLevel M n (u, v)).val = u.val + v.val := rfl

private def coprimeIsogenyLevelMap (f₂ f₃ : M →+ N) (n : ℕ+) :
    torsionLevel M n →+ torsionLevel N n :=
  (joinLevel N n).toAddMonoidHom.comp
    (((torsionLevelMap f₃ (twoPart n)).prodMap (torsionLevelMap f₂ (oddPart n))).comp
      (joinLevel M n).symm.toAddMonoidHom)

private theorem coprimeIsogenyLevelMap_join (f₂ f₃ : M →+ N) (n : ℕ+)
    (u : torsionLevel M (twoPart n)) (v : torsionLevel M (oddPart n)) :
    coprimeIsogenyLevelMap f₂ f₃ n (joinLevel M n (u, v)) =
      joinLevel N n (torsionLevelMap f₃ _ u, torsionLevelMap f₂ _ v) := by
  change joinLevel N n (((torsionLevelMap f₃ (twoPart n)).prodMap
    (torsionLevelMap f₂ (oddPart n))) ((joinLevel M n).symm (joinLevel M n (u, v)))) = _
  rw [AddEquiv.symm_apply_apply]
  rfl

private theorem coprimeIsogenyLevelMap_bijective
    (f₂ f₃ : M →+ N) (hf₂ : Function.Surjective f₂) (hf₃ : Function.Surjective f₃)
    (hk₂ : ∀ x : M, f₂ x = 0 → (2 : ℕ) • x = 0)
    (hk₃ : ∀ x : M, f₃ x = 0 → (3 : ℕ) • x = 0) (n : ℕ+) :
    Function.Bijective (coprimeIsogenyLevelMap f₂ f₃ n) :=
  (joinLevel N n).bijective.comp
    ((Function.Bijective.prodMap
      (torsionLevelMap_bijective_of_coprime f₃ 3 hf₃ hk₃ (twoPart n) (coprime_twoPart_three n))
      (torsionLevelMap_bijective_of_coprime f₂ 2 hf₂ hk₂ (oddPart n) (coprime_oddPart_two n))).comp
      (joinLevel M n).symm.bijective)

private def transitionPart (M : Type*) [AddCommGroup M] {a b : ℕ+} (m : ℕ+)
    (h : (b : ℕ) ∣ (a : ℕ) * (m : ℕ)) (x : torsionLevel M b) : torsionLevel M a :=
  ⟨(m : ℕ) • x.val, by
    change (a : ℕ) • ((m : ℕ) • x.val) = 0
    obtain ⟨k, hk⟩ := h
    rw [← mul_nsmul', hk, mul_nsmul, x.property, nsmul_zero]⟩

private theorem twoPart_dvd_transition (n m : ℕ+) :
    (twoPart (n * m) : ℕ) ∣ (twoPart n : ℕ) * (m : ℕ) := by
  rw [twoPart_mul, PNat.mul_coe]
  exact Nat.mul_dvd_mul_left _ (Nat.ordProj_dvd m 2)

private theorem oddPart_dvd_transition (n m : ℕ+) :
    (oddPart (n * m) : ℕ) ∣ (oddPart n : ℕ) * (m : ℕ) := by
  rw [oddPart_mul, PNat.mul_coe]
  exact Nat.mul_dvd_mul_left _ (Nat.ordCompl_dvd m 2)

private theorem transition_joinLevel (M : Type*) [AddCommGroup M] (n m : ℕ+)
    (u : torsionLevel M (twoPart (n * m))) (v : torsionLevel M (oddPart (n * m))) :
    torsionTransition M n m (joinLevel M (n * m) (u, v)) =
      joinLevel M n (transitionPart M m (twoPart_dvd_transition n m) u,
        transitionPart M m (oddPart_dvd_transition n m) v) := by
  apply Subtype.ext
  change (m : ℕ) • (joinLevel M (n * m) (u, v)).val = _
  rw [joinLevel_val, joinLevel_val, nsmul_add]
  rfl

private theorem coprimeIsogenyLevelMap_transition
    (f₂ f₃ : M →+ N) (n m : ℕ+) (x : torsionLevel M (n * m)) :
    torsionTransition N n m (coprimeIsogenyLevelMap f₂ f₃ (n * m) x) =
      coprimeIsogenyLevelMap f₂ f₃ n (torsionTransition M n m x) := by
  obtain ⟨⟨u,v⟩, rfl⟩ := (joinLevel M (n * m)).surjective x
  rw [coprimeIsogenyLevelMap_join, transition_joinLevel, transition_joinLevel,
    coprimeIsogenyLevelMap_join]
  apply Subtype.ext
  rw [joinLevel_val, joinLevel_val]
  change (m : ℕ) • f₃ u.val + (m : ℕ) • f₂ v.val =
    f₃ ((m : ℕ) • u.val) + f₂ ((m : ℕ) • v.val)
  rw [map_nsmul, map_nsmul]

/-- The maps on the actual torsion levels preserve the full inverse limit. -/
def coprimeIsogenyMap (f₂ f₃ : M →+ N) : FullTateModule M →+ FullTateModule N where
  toFun x := ⟨fun n => coprimeIsogenyLevelMap f₂ f₃ n (projection M n x), by
    intro n m
    change torsionTransition N n m
        (coprimeIsogenyLevelMap f₂ f₃ (n * m) (projection M (n * m) x)) =
      coprimeIsogenyLevelMap f₂ f₃ n (projection M n x)
    have hx : torsionTransition M n m (projection M (n * m) x) = projection M n x :=
      x.property n m
    rw [coprimeIsogenyLevelMap_transition, hx]⟩
  map_zero' := by
    apply ext (M := N)
    intro n
    exact congrArg Subtype.val ((coprimeIsogenyLevelMap f₂ f₃ n).map_zero)
  map_add' x y := by
    apply ext (M := N)
    intro n
    exact congrArg Subtype.val ((coprimeIsogenyLevelMap f₂ f₃ n).map_add
      (projection M n x) (projection M n y))

theorem continuous_coprimeIsogenyMap (f₂ f₃ : M →+ N) : Continuous (coprimeIsogenyMap f₂ f₃) := by
  let (n : ℕ+) := torsionLevelTopology M n
  let (n : ℕ+) := torsionLevelTopology N n
  have (n : ℕ+) : DiscreteTopology (torsionLevel M n) := ⟨rfl⟩
  apply Continuous.subtype_mk
  apply continuous_pi
  intro n
  change Continuous (fun x : FullTateModule M => coprimeIsogenyLevelMap f₂ f₃ n (projection M n x))
  exact (continuous_of_discreteTopology : Continuous (coprimeIsogenyLevelMap f₂ f₃ n)).comp
    (continuous_projection M n)

theorem coprimeIsogenyMap_bijective
    (f₂ f₃ : M →+ N) (hf₂ : Function.Surjective f₂) (hf₃ : Function.Surjective f₃)
    (hk₂ : ∀ x : M, f₂ x = 0 → (2 : ℕ) • x = 0)
    (hk₃ : ∀ x : M, f₃ x = 0 → (3 : ℕ) • x = 0) :
    Function.Bijective (coprimeIsogenyMap f₂ f₃) := by
  have h := coprimeIsogenyLevelMap_bijective f₂ f₃ hf₂ hf₃ hk₂ hk₃
  constructor
  · intro x y hxy
    apply ext
    intro n
    have hz : coprimeIsogenyLevelMap f₂ f₃ n (projection M n x) =
        coprimeIsogenyLevelMap f₂ f₃ n (projection M n y) := congrArg (projection N n) hxy
    exact congrArg Subtype.val ((h n).injective hz)
  · intro y
    let e (n : ℕ+) := Equiv.ofBijective _ (h n)
    let x : FullTateModule M := ⟨fun n => (e n).symm (projection N n y), by
      intro n m
      apply (e n).injective
      change coprimeIsogenyLevelMap f₂ f₃ n
          (torsionTransition M n m ((e (n * m)).symm (projection N (n * m) y))) =
        e n ((e n).symm (projection N n y))
      rw [← coprimeIsogenyLevelMap_transition, (e n).apply_symm_apply]
      have hy : coprimeIsogenyLevelMap f₂ f₃ (n * m)
          ((e (n * m)).symm (projection N (n * m) y)) = projection N (n * m) y :=
        (e (n * m)).apply_symm_apply _
      rw [hy]
      exact y.property n m⟩
    refine ⟨x, ext (fun n => ?_)⟩
    change ((e n) ((e n).symm (projection N n y))).val = (projection N n y).val
    exact congrArg Subtype.val ((e n).apply_symm_apply (projection N n y))

/-- The two patched Tate maps act in the multiplicative notation used for
fundamental groups. -/
def coprimeIsogenyHom (f₂ f₃ : M →+ N) : Multiplicative (FullTateModule M) →ₜ*
    Multiplicative (FullTateModule N) where
  toFun x := Multiplicative.ofAdd (coprimeIsogenyMap f₂ f₃ (Multiplicative.toAdd x))
  map_one' := (coprimeIsogenyMap f₂ f₃).map_zero
  map_mul' x y := (coprimeIsogenyMap f₂ f₃).map_add x y
  continuous_toFun := continuous_coprimeIsogenyMap f₂ f₃

/-- The degree-two and degree-three maps give a topological equivalence of
the actual full Tate modules. -/
def coprimeIsogenyEquiv [CompactSpace (FullTateModule M)]
    (f₂ f₃ : M →+ N) (hf₂ : Function.Surjective f₂) (hf₃ : Function.Surjective f₃)
    (hk₂ : ∀ x : M, f₂ x = 0 → (2 : ℕ) • x = 0)
    (hk₃ : ∀ x : M, f₃ x = 0 → (3 : ℕ) • x = 0) :
    Multiplicative (FullTateModule M) ≃ₜ* Multiplicative (FullTateModule N) := by
  let : CompactSpace (Multiplicative (FullTateModule M)) := inferInstanceAs
    (CompactSpace (FullTateModule M))
  let : T2Space (Multiplicative (FullTateModule N)) := inferInstanceAs
    (T2Space (FullTateModule N))
  exact ContinuousMulEquiv.ofBijectiveCompactToT2 (coprimeIsogenyHom f₂ f₃).toMonoidHom
    (coprimeIsogenyHom f₂ f₃).continuous (coprimeIsogenyMap_bijective f₂ f₃ hf₂ hf₃ hk₂ hk₃)

private theorem torsionLevelMap_joinLevel (a : M →+ N) (n : ℕ+)
    (u : torsionLevel M (twoPart n)) (v : torsionLevel M (oddPart n)) :
    torsionLevelMap a n (joinLevel M n (u, v)) =
      joinLevel N n (torsionLevelMap a _ u, torsionLevelMap a _ v) := by
  apply Subtype.ext
  change a (joinLevel M n (u, v)).val =
    (joinLevel N n (torsionLevelMap a _ u, torsionLevelMap a _ v)).val
  rw [joinLevel_val, joinLevel_val, map_add]
  rfl

/-- Coefficient actions that commute with both point maps commute with the
patched map on the same full Tate inverse limit. -/
theorem coprimeIsogenyHom_commutes (f₂ f₃ : M →+ N) (a : M →+ M) (b : N →+ N)
    (h₂ : ∀ x, f₂ (a x) = b (f₂ x)) (h₃ : ∀ x, f₃ (a x) = b (f₃ x))
    (z : Multiplicative (FullTateModule M)) :
    coprimeIsogenyHom f₂ f₃ (mapHom a z) = mapHom b (coprimeIsogenyHom f₂ f₃ z) := by
  apply Multiplicative.toAdd.injective
  apply ext (M := N)
  intro n
  let zₙ := projection M n (Multiplicative.toAdd z)
  change (coprimeIsogenyLevelMap f₂ f₃ n (torsionLevelMap a n zₙ)).val =
    b (coprimeIsogenyLevelMap f₂ f₃ n zₙ).val
  obtain ⟨⟨u,v⟩, h⟩ := (joinLevel M n).surjective zₙ
  rw [← h, torsionLevelMap_joinLevel, coprimeIsogenyLevelMap_join, coprimeIsogenyLevelMap_join,
    joinLevel_val, joinLevel_val, map_add]
  exact congrArg₂ (· + ·) (h₃ u.val) (h₂ v.val)

/-- The continuous equivalence has the same equivariance as its coordinate
map. -/
theorem coprimeIsogenyEquiv_commutes [CompactSpace (FullTateModule M)]
    (f₂ f₃ : M →+ N) (hf₂ : Function.Surjective f₂) (hf₃ : Function.Surjective f₃)
    (hk₂ : ∀ x : M, f₂ x = 0 → (2 : ℕ) • x = 0)
    (hk₃ : ∀ x : M, f₃ x = 0 → (3 : ℕ) • x = 0)
    (a : M →+ M) (b : N →+ N)
    (h₂ : ∀ x, f₂ (a x) = b (f₂ x)) (h₃ : ∀ x, f₃ (a x) = b (f₃ x))
    (z : Multiplicative (FullTateModule M)) :
    coprimeIsogenyEquiv f₂ f₃ hf₂ hf₃ hk₂ hk₃ (mapHom a z) =
      mapHom b (coprimeIsogenyEquiv f₂ f₃ hf₂ hf₃ hk₂ hk₃ z) :=
  coprimeIsogenyHom_commutes f₂ f₃ a b h₂ h₃ z

end ProCGroups.FullTateModule
