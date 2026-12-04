import Fpt.Section03.General.OpenGaloisQuotient
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90
import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Topology.Instances.ZMod
import Mathlib.Topology.Piecewise
import Mathlib.Tactic

/-! Quadratic Kummer characters on an absolute Galois group. The sign of
the action on a square root gives a continuous character. We use the
multiplicative form of the additive group of the field with two elements. -/
namespace Fpt.MilneLocalEuler
noncomputable section
open Multiplicative
abbrev SignGroup := Multiplicative (ZMod 2)

private theorem sign_cases (s : SignGroup) : s = 1 ∨ s = ofAdd 1 := by
  change s.toAdd = 0 ∨ s.toAdd = 1
  exact (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) _

/-- View an element of the abstract group of two signs as a unit in a field. -/
def signUnit (L : Type*) [Field L] : SignGroup →* Lˣ where
  toFun s := if s = 1 then 1 else -1
  map_one' := by simp
  map_mul' s t := by
    rcases sign_cases s with rfl | rfl <;> rcases sign_cases t with rfl | rfl <;>
      simp [show ofAdd (1 : ZMod 2) * ofAdd 1 = 1 by decide,
        show ofAdd (1 : ZMod 2) ≠ 1 by decide]

private theorem signUnit_injective (L : Type*) [Field L] [NeZero (2:L)] :
    Function.Injective (signUnit L) := by
  have hn : (1:L) ≠ -1 := fun h => (NeZero.ne (2:L)) (by linear_combination h)
  intro s t h
  rcases sign_cases s with rfl | rfl <;> rcases sign_cases t with rfl | rfl <;>
    first | rfl | exfalso; simpa [signUnit, show ofAdd (1 : ZMod 2) ≠ 1 by decide, hn, Ne.symm hn]
      using congrArg (fun u : Lˣ => (u : L)) h

@[simp] theorem signUnit_sq (L : Type*) [Field L] (s : SignGroup) :
    (signUnit L s : L) ^ 2 = 1 := by
  rcases sign_cases s with rfl | rfl <;> simp [signUnit, show ofAdd (1 : ZMod 2) ≠ 1 by decide]

@[simp] theorem signUnit_map {K L : Type*} [Field K] [Field L] (j : K →+* L) (s : SignGroup) :
    j (signUnit K s : K) = (signUnit L s : L) := by
  rcases sign_cases s with rfl | rfl <;> simp [signUnit, show ofAdd (1 : ZMod 2) ≠ 1 by decide]

abbrev QuadraticCharacter (K S : Type*) [Field K] [Field S] [Algebra K S] :=
  Gal(S/K) →ₜ* SignGroup

variable {K S : Type*} [Field K] [Field S] [Algebra K S] [IsGalois K S]
  [NeZero (2:S)]

private def rootSign (t : S) (g : Gal(S/K)) : SignGroup :=
  open Classical in if g t = t then 1 else ofAdd 1

omit [IsGalois K S] [NeZero (2:S)] in
private theorem rootSign_spec (t : S) {a : K} (h : t^2 = algebraMap K S a) (g : Gal(S/K)) :
    g t = (signUnit S (rootSign t g) : S) * t := by
  classical
  have hs : (g t)^2 = t^2 := by rw [← map_pow, h, g.commutes]
  by_cases he : g t = t
  · simp [rootSign, he]
  · simpa [rootSign, he, signUnit, show ofAdd (1 : ZMod 2) ≠ 1 by decide] using
      (sq_eq_sq_iff_eq_or_eq_neg.mp hs).resolve_left he

/-- The quadratic character read on a specified nonzero square root. -/
def rootCharacter {a : K} (t : S) (ht : t ≠ 0) (h : t^2 = algebraMap K S a) :
    QuadraticCharacter K S where
  toFun := rootSign t
  map_one' := by classical simp [rootSign]
  map_mul' g j := by
    apply signUnit_injective S
    apply Units.ext
    apply mul_right_cancel₀ ht
    rw [← rootSign_spec t h, map_mul, Units.val_mul, mul_assoc, ← rootSign_spec t h]
    change g (j t) = (signUnit S (rootSign t g) : S) * j t
    have fixed (s : SignGroup) : g (signUnit S s : S) = (signUnit S s : S) := signUnit_map g.toRingHom s
    rw [rootSign_spec t h j, map_mul, fixed, rootSign_spec t h g]
    ring
  continuous_toFun := by
    classical
    let H := MulAction.stabilizer Gal(S/K) t
    have ho : IsOpen (H : Set Gal(S/K)) := stabilizer_isOpen_of_isIntegral t
    have hc : IsClopen (H : Set Gal(S/K)) := ⟨H.isClosed_of_isOpen ho, ho⟩
    change Continuous ((H : Set Gal(S/K)).piecewise (fun _ => (1 : SignGroup)) (fun _ => ofAdd 1))
    exact continuous_const.piecewise (fun x hx => False.elim (by simp [hc.frontier_eq] at hx))
      continuous_const

variable [IsSepClosed S]

private def chosenRoot (a : Kˣ) : S :=
  (IsSepClosed.exists_pow_nat_eq (algebraMap K S (a:K)) 2).choose

omit [IsGalois K S] in
private theorem chosenRoot_sq (a : Kˣ) : (chosenRoot (S:=S) a)^2 = algebraMap K S (a:K) :=
  (IsSepClosed.exists_pow_nat_eq (algebraMap K S (a:K)) 2).choose_spec

omit [IsGalois K S] in
private theorem chosenRoot_ne (a : Kˣ) : chosenRoot (S:=S) a ≠ 0 := by
  intro h
  have e := chosenRoot_sq (S:=S) a
  rw [h, zero_pow (by decide : 2 ≠ 0)] at e
  exact a.ne_zero ((algebraMap K S).injective (by simpa only [map_zero] using e.symm))

private def unitCharacter (a : Kˣ) : QuadraticCharacter K S :=
  rootCharacter _ (chosenRoot_ne a) (chosenRoot_sq a)

/-- Either choice of square root realizes the same character. -/
private theorem action_on_root (a : Kˣ) (t : S) (ht : t^2 = algebraMap K S (a:K)) (g : Gal(S/K)) :
    g t = (signUnit S (unitCharacter a g) : S) * t := by
  have eqn := rootSign_spec (chosenRoot (S:=S) a) (chosenRoot_sq a) g
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (ht.trans (chosenRoot_sq a).symm) with h | h
  · rw [h]; exact eqn
  · rw [h, map_neg, mul_neg]; exact congrArg Neg.neg eqn

private theorem sign_eq_of_action {a : Kˣ} (t : S) (ht : t^2 = algebraMap K S (a:K))
    (g : Gal(S/K)) (s : SignGroup) (eqn : g t = (signUnit S s : S) * t) : unitCharacter a g = s := by
  apply signUnit_injective S
  apply Units.ext
  have hn : t ≠ 0 := fun h => a.ne_zero ((algebraMap K S).injective (by simpa [h] using ht.symm))
  exact mul_right_cancel₀ hn ((action_on_root a t ht g).symm.trans eqn)

/-- The Kummer homomorphism sends a unit to the sign of the action on its square roots. -/
def quadraticCharacterMap : Kˣ →* QuadraticCharacter K S where
  toFun := unitCharacter
  map_one' := by
    ext g
    apply sign_eq_of_action (1:S) (by simp)
    change g 1 = (signUnit S 1 : S) * 1
    simp
  map_mul' a b := by
    ext g
    let r := chosenRoot (S:=S) a
    let t := chosenRoot (S:=S) b
    have hr : r ^ 2 = algebraMap K S (a:K) := chosenRoot_sq a
    have ht : t ^ 2 = algebraMap K S (b:K) := chosenRoot_sq b
    apply sign_eq_of_action (r*t) (by rw [mul_pow, hr, ht, Units.val_mul, map_mul])
    change g (r*t) = (signUnit S (unitCharacter a g * unitCharacter b g) : S) * (r*t)
    rw [map_mul, action_on_root a r hr, action_on_root b t ht, map_mul, Units.val_mul]
    ring

/-- The Kummer character gives the action on any chosen square root. -/
theorem quadraticCharacterMap_on_root (a : Kˣ) (t : S) (ht : t^2 = algebraMap K S (a:K))
    (g : Gal(S/K)) : g t = (signUnit S (quadraticCharacterMap (S:=S) a g) : S) * t :=
  action_on_root a t ht g

theorem quadraticCharacterMap_ker :
    (quadraticCharacterMap (K:=K) (S:=S)).ker = (powMonoidHom 2 : Kˣ →* Kˣ).range := by
  ext a
  constructor
  · intro h
    have fixed (g : Gal(S/K)) : g (chosenRoot (S:=S) a) = chosenRoot a := by
      have he : unitCharacter a g = (1:SignGroup) := DFunLike.congr_fun h g
      rw [action_on_root a _ (chosenRoot_sq a) g, he, map_one, Units.val_one, one_mul]
    obtain ⟨b,hb⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr fixed
    have hb0 : b ≠ 0 := fun hh => chosenRoot_ne (S:=S) a (by simp [← hb, hh])
    refine ⟨Units.mk0 b hb0, Units.ext ?_⟩
    change b^2 = (a:K)
    apply (algebraMap K S).injective
    rw [map_pow, hb, chosenRoot_sq]
  · rintro ⟨b,rfl⟩
    change quadraticCharacterMap (S:=S) (b^2) = 1
    ext g
    apply sign_eq_of_action (algebraMap K S (b:K)) (by simp)
    change g (algebraMap K S (b:K)) = (signUnit S 1 : S) * algebraMap K S (b:K)
    simp

omit [NeZero (2:S)] [IsSepClosed S] in
/-- Finite Galois descent and Hilbert 90 provide an eigenvector for every
continuous quadratic character, including the trivial character. -/
theorem exists_sign_eigenvector (χ : QuadraticCharacter K S) :
    ∃ t : S, t ≠ 0 ∧ ∀ g : Gal(S/K), g t = (signUnit S (χ g) : S) * t := by
  have ho : IsOpen (χ.toMonoidHom.ker : Set Gal(S/K)) :=
    χ.continuous.isOpen_preimage _ (isOpen_discrete ({1} : Set SignGroup))
  obtain ⟨M, hfin, hgal, e, he⟩ := Kummer.open_galois_image χ.toMonoidHom ho
  let ψ : Gal(M/K) →* SignGroup := χ.toMonoidHom.range.subtype.comp e.symm.toMonoidHom
  let f : Gal(M/K) →* Mˣ := (signUnit M).comp ψ
  have hf : groupCohomology.IsMulCocycle₁ f := by
    intro g j
    have hfixed : g • f j = f j := Units.ext (signUnit_map g.toRingHom (ψ j))
    rw [map_mul, hfixed, mul_comm]
  obtain ⟨u,hu⟩ := groupCohomology.isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units f hf
  refine ⟨M.val (u:M), M.val.injective.ne u.ne_zero, fun g => ?_⟩
  let σ := g.restrictNormal M
  have hψ : ψ σ = χ g := by
    change (e.symm σ).val = (χ.toMonoidHom.rangeRestrict g).val
    exact congrArg Subtype.val (e.symm_apply_eq.mpr (he g).symm)
  have heigen : σ (u:M) = (signUnit M (ψ σ) : M) * (u:M) :=
    congrArg (fun v : Mˣ => (v:M)) (eq_mul_of_div_eq (hu σ))
  calc
    g (M.val (u:M)) = M.val (σ (u:M)) := (g.restrictNormal_commutes M (u:M)).symm
    _ = _ := by
      rw [heigen, map_mul, hψ]
      exact congrArg (fun s : S => s * M.val (u:M)) (signUnit_map M.val.toRingHom (χ g))

theorem quadraticCharacterMap_surjective :
    Function.Surjective (quadraticCharacterMap (K:=K) (S:=S)) := by
  intro χ
  obtain ⟨t,ht,he⟩ := exists_sign_eigenvector χ
  have fixed (g : Gal(S/K)) : g (t^2) = t^2 := by rw [map_pow, he, mul_pow, signUnit_sq, one_mul]
  obtain ⟨a,ha⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr fixed
  have ha0 : a ≠ 0 := fun h => (pow_ne_zero 2 ht) (by simpa [h] using ha.symm)
  let u := Units.mk0 a ha0
  refine ⟨u, ?_⟩
  ext g
  exact sign_eq_of_action t ha.symm g (χ g) (he g)

/-- Quadratic Kummer theory identifies square classes with continuous
quadratic characters of the absolute Galois group. -/
def squareClassCharacterEquiv :
    (Kˣ ⧸ (powMonoidHom 2 : Kˣ →* Kˣ).range) ≃* QuadraticCharacter K S :=
  (QuotientGroup.quotientMulEquivOfEq (quadraticCharacterMap_ker (S:=S)).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective quadraticCharacterMap quadraticCharacterMap_surjective)

end
end Fpt.MilneLocalEuler
