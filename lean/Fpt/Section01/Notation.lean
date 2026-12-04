import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.FieldTheory.RatFunc.Valuation
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Data.ENat.Lattice

/-! Section 1.2. Closed places include infinity. Mathlib uses multiplicative
valuations, so a pole of order m has value exp(m), not exp(-m). -/
namespace Fpt
open Polynomial
open scoped IntermediateField

variable {k : Type*} [Field k]

def IsConstant (x : RatFunc k) : Prop := ∃ a : k, x = RatFunc.C a

def InPolyRing (x u : RatFunc k) : Prop := ∃ f : Polynomial k, aeval u f = x

def InPrimePolyRing (p : ℕ) [Fact p.Prime] [CharP k p] (x u : RatFunc k) : Prop :=
  ∃ f : Polynomial (ZMod p), f.eval₂ (ZMod.castHom (dvd_refl p) _) u = x

def g (Q : ℕ) {A : Type*} [Ring A] (x : A) : A := x ^ Q - x

def epsilon (p : ℕ) : ℕ := if p = 2 then 2 else 1

def IsPower (p n : ℕ) : Prop := ∃ e : ℕ, n = p ^ e

def HasRootAtDepth (p : ℕ) (x : RatFunc k) (d : ℕ) : Prop :=
  ∃ y : RatFunc k, y ^ (p ^ d) = x

/-- The supremum is infinity for constants over a perfect constant field. -/
noncomputable def depth (p : ℕ) (x : RatFunc k) : ℕ∞ :=
  ⨆ d : { d : ℕ // HasRootAtDepth p x d }, (d.val : ℕ∞)

noncomputable def height (x : RatFunc k) : ℕ := max x.num.natDegree x.denom.natDegree

theorem height_eq_finrank (x : RatFunc k) :
    height x = Module.finrank (IntermediateField.adjoin k {x}) (RatFunc k) :=
  (RatFunc.finrank_eq_max_natDegree x).symm

@[simp] theorem height_eq_zero_iff (x : RatFunc k) : height x = 0 ↔ IsConstant x := by
  rw [height, Nat.max_eq_zero_iff]
  exact x.eq_C_iff.symm

theorem transcendental_of_nonconstant {x : RatFunc k} (hx : ¬IsConstant x) :
    Transcendental k x := x.transcendental_of_ne_C hx

theorem polyRing_iff_adjoin (x u : RatFunc k) :
    InPolyRing x u ↔ x ∈ Algebra.adjoin k {u} := by
  rw [Algebra.adjoin_singleton_eq_range_aeval]
  rfl

@[simp] theorem polyRing_X (x : RatFunc k) : InPolyRing x RatFunc.X ↔
    ∃ f : Polynomial k, algebraMap (Polynomial k) (RatFunc k) f = x := by
  simp [InPolyRing]

theorem polyRing_frac (x u : RatFunc k) :
    (∃ y : RatFunc k, y ≠ 0 ∧ InPolyRing y u ∧ InPolyRing (x * y) u) ↔
      x ∈ IntermediateField.adjoin k {u} := by
  rw [IntermediateField.mem_adjoin_simple_iff]
  constructor
  · rintro ⟨y, hy, ⟨s, hs⟩, ⟨r, hr⟩⟩
    exact ⟨r, s, (eq_div_iff (hs ▸ hy : aeval u s ≠ 0)).mpr (by rw [hs, hr])⟩
  · rintro ⟨r, s, rfl⟩
    by_cases h : aeval u s = 0
    · exact ⟨1, one_ne_zero, ⟨1, map_one _⟩, ⟨0, by simp [h]⟩⟩
    · exact ⟨_, h, ⟨s, rfl⟩, ⟨r, (div_mul_cancel₀ _ h).symm⟩⟩

/-- Closed points of the affine line together with the place at infinity. -/
abbrev Place (k : Type*) [Field k] := Option (IsDedekindDomain.HeightOneSpectrum (Polynomial k))

noncomputable def Place.val (P : Place k) : Valuation (RatFunc k) (WithZero (Multiplicative ℤ)) := by
  classical
  exact P.elim (RatFunc.inftyValuation k) (fun v => v.valuation (RatFunc k))

def Place.Regular (P : Place k) (x : RatFunc k) : Prop := P.val x ≤ 1

def Place.PoleOfOrder (P : Place k) (x : RatFunc k) (m : ℕ) : Prop :=
  0 < m ∧ P.val x = WithZero.exp (m : ℤ)

end Fpt
