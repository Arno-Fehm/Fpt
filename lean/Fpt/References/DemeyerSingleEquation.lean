import Fpt.References.Demeyer
import Fpt.References.SingleEquation
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.PrincipalIdealDomain

/-! Demeyer's single-equation conclusion over a finite polynomial ring.
The Boolean compression uses a positive polynomial nonvanishing test
valid over k[T]. All remaining parameters are specialized to coefficients
of the single equation. -/
namespace Fpt.Demeyer
noncomputable section
open Polynomial
variable {k : Type} [Field k]

/-- Chinese-remainder certificate. A multiple of T is congruent to one
modulo T−1, and its product with its predecessor is a multiple of f. -/
theorem polynomial_ne_zero_iff (f : Polynomial k) : f≠0 ↔ ∃ y a b c : Polynomial k,
    y=X*a ∧ y-1=(X-1)*b ∧ y*(y-1)=f*c := by
  constructor
  · intro hf
    let S := (X : Polynomial k)-1
    let m := f.rootMultiplicity 1
    obtain ⟨r,hr,hr'⟩ := f.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hf 1
    have he : f=S^m*r := by simpa only [S,m,map_one] using hr
    have hS : Irreducible S := by simpa only [S,map_one] using irreducible_X_sub_C (1:k)
    have hSx : IsCoprime (X : Polynomial k) S := ⟨1,-1,by dsimp [S]; ring⟩
    have hSr : IsCoprime r S := (hS.coprime_iff_not_dvd.mpr (by simpa only [S,map_one] using hr')).symm
    have hcop : IsCoprime (X*r) (S^(m+1)) := (hSx.mul_left hSr).pow_right
    obtain ⟨a,b,hab⟩ := hcop
    let y := a*(X*r)
    have hy : y-1 = -b*S^(m+1) := by dsimp only [y]; linear_combination hab
    refine ⟨y,a*r,-b*S^m,-a*X*b*S,by dsimp only [y]; ring,?_,?_⟩
    · rw [hy,pow_succ]
      change _=S*_
      ring
    · rw [hy,he,pow_succ]
      dsimp only [y]
      ring
  · rintro ⟨y,a,b,c,hy,hy',he⟩ rfl
    rw [zero_mul,mul_eq_zero] at he
    rcases he with h | h
    · have h₁ := congrArg (Polynomial.eval 1) hy'
      simp [h] at h₁
    · have h₀ := congrArg (Polynomial.eval 0) hy
      simp [sub_eq_zero.mp h] at h₀

theorem quadratic_zero_iff (a b : Polynomial k) : a^2-X*b^2=0 ↔ a=0 ∧ b=0 := by
  refine ⟨fun h => ?_,by rintro ⟨rfl,rfl⟩; simp⟩
  have he := sub_eq_zero.mp h
  by_cases hb : b=0
  · simp [hb] at he
    exact ⟨he,hb⟩
  · have hh := congrArg natDegree he
    rw [natDegree_pow,natDegree_mul X_ne_zero (pow_ne_zero _ hb),natDegree_X,natDegree_pow] at hh
    omega

section Syntax
open MvPolynomial
variable {α : Type}

private def norm (T : α) : SingleEquation.Norm α :=
  MvPolynomial.X (.inl 0)^2-MvPolynomial.X (.inr T)*MvPolynomial.X (.inl 1)^2

private theorem norm_anisotropic (T : α) (v : α → Polynomial k) (hT : v T=Polynomial.X) :
    SingleEquation.Anisotropic (norm T) v := by
  intro a b
  simpa [norm,hT] using quadratic_zero_iff a b

/-- Substitution of y=Ta leaves three polynomial witnesses in the
nonvanishing certificate and two equations to combine. -/
private def notEqual (T : α) (s t : Term α) : DDF.Equation α :=
  let l := MvPolynomial.rename (Sum.inl (β := Fin 3))
  let T' : Term (α ⊕ Fin 3) := MvPolynomial.X (.inl T)
  let w := fun j : Fin 3 => (MvPolynomial.X (.inr j) : Term (α ⊕ Fin 3))
  let y := T'*w 0
  let h := y-1-(T'-1)*w 1
  let g := y*(y-1)-l (s-t)*w 2
  ⟨3,h^2-T'*g^2⟩

private theorem notEqual_iff (T : α) (s t : Term α) (v : α → Polynomial k) (hT : v T=Polynomial.X) :
    (notEqual T s t).Holds v ↔ ¬(MatrixFormula.eqn s t).Realize v := by
  change (∃ w : Fin 3 → Polynomial k,
    eval₂Hom (Int.castRingHom (Polynomial k)) (Sum.elim v w) (notEqual T s t).poly=0) ↔
    eval₂Hom (Int.castRingHom (Polynomial k)) v s ≠ eval₂Hom (Int.castRingHom (Polynomial k)) v t
  rw [← sub_ne_zero,← map_sub,polynomial_ne_zero_iff]
  simp only [notEqual,map_sub,map_mul,map_pow,map_one,eval₂Hom_X',Sum.elim_inr,Sum.elim_inl,
    eval₂Hom_rename,Function.comp_def,hT,quadratic_zero_iff]
  simp only [sub_eq_zero]
  constructor
  · rintro ⟨w,ha,hb⟩
    exact ⟨_,w 0,w 1,w 2,rfl,ha,hb⟩
  · rintro ⟨y,a,b,c,rfl,ha,hb⟩
    exact ⟨![a,b,c],ha,hb⟩

/-- Over k[T] a general existential ring formula with a named T can be
compressed to one equation. -/
def compress (T : α) (φ : EFormula α) : DDF.Equation α :=
  SingleEquation.compressWith (norm T) φ (notEqual (.inl T))

theorem compress_iff (T : α) (φ : EFormula α) (v : α → Polynomial k) (hT : v T=Polynomial.X) :
    (compress T φ).Holds v ↔ φ.Realize v :=
  SingleEquation.compressWith_iff (norm T) φ _ v (norm_anisotropic T v hT)
    (fun w s t => notEqual_iff _ s t (Sum.elim v w) hT)

end Syntax

open MvPolynomial

/-- Specializing named parameters yields actual coefficients in k[T]. -/
private def specialize {n m : ℕ} (a : k) (P : Term ((Fin n ⊕ Bool) ⊕ Fin m)) :
    MvPolynomial (Fin n ⊕ Fin m) (Polynomial k) :=
  eval₂Hom (Int.castRingHom _) (Sum.elim
    (Sum.elim (fun j => MvPolynomial.X (.inl j)) (fun b => MvPolynomial.C (Fractions.polynomialParams a b)))
    (fun j => MvPolynomial.X (.inr j))) P

private theorem specialize_eval {n m : ℕ} (a : k) (P : Term ((Fin n ⊕ Bool) ⊕ Fin m))
    (v : Fin n → Polynomial k) (w : Fin m → Polynomial k) :
    MvPolynomial.eval (Sum.elim v w) (specialize a P) =
      eval₂Hom (Int.castRingHom _) (Sum.elim (Sum.elim v (Fractions.polynomialParams a)) w) P := by
  unfold specialize
  rw [map_eval₂Hom]
  apply congrArg₂ (fun i v => eval₂Hom i v P)
  · exact Subsingleton.elim _ _
  · funext j
    rcases j with (i|j)|l <;> simp

/-- Polynomials with arbitrary coefficients are ring terms with named
coefficients. This direction needs only finitely many names in the term. -/
private theorem term_with_coefficients {R : Type} [CommRing R] {n m : ℕ}
    (P : MvPolynomial (Fin n ⊕ Fin m) R) :
    ∃ t : Term ((Fin n ⊕ R) ⊕ Fin m), ∀ (v : Fin n → R) (w : Fin m → R),
      eval₂Hom (Int.castRingHom R) (Sum.elim (Sum.elim v id) w) t = MvPolynomial.eval (Sum.elim v w) P := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨MvPolynomial.X (.inl (.inr a)),fun _ _ => by simp⟩
  | add f g hf hg =>
    obtain ⟨s,hs⟩ := hf
    obtain ⟨t,ht⟩ := hg
    exact ⟨s+t,fun v w => by rw [map_add,map_add,hs,ht]⟩
  | mul_X f j hf =>
    obtain ⟨s,hs⟩ := hf
    let name : (Fin n ⊕ R) ⊕ Fin m := Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr j
    refine ⟨s*MvPolynomial.X name,fun v w => ?_⟩
    rw [map_mul,map_mul,hs,eval₂Hom_X']
    cases j <;> simp [name]

/-- The coefficient form of Demeyer's theorem. No constants besides
coefficients of the single determining polynomial need to be named. -/
def SingleEquationDPRM (p : ℕ) : Prop :=
  ∀ (k : Type) [Field k] [Finite k] [CharP k p] [Primcodable k] (n : ℕ)
    (s : (Fin n → Polynomial k) → Prop),
    (PolynomialCodes.presentation (k := k)).CE s ↔
      ∃ m : ℕ, ∃ P : MvPolynomial (Fin n ⊕ Fin m) (Polynomial k),
        ∀ v : Fin n → Polynomial k, s v ↔ ∃ w : Fin m → Polynomial k, MvPolynomial.eval (Sum.elim v w) P=0

theorem singleEquation_of_polynomialDPRM {p : ℕ} [Fact p.Prime] (h : PolynomialDPRM p) :
    SingleEquationDPRM p := by
  intro k _ _ _ _ n s
  constructor
  · intro hs
    let : Algebra (ZMod p) k := (ZMod.castHom (dvd_refl p) k).toAlgebra
    let := Fintype.ofFinite k
    obtain ⟨a,ha⟩ := Field.exists_primitive_element_of_finite_top (ZMod p) k
    obtain ⟨φ,hφ⟩ := h k a ha n s hs
    let T : Fin n ⊕ Bool := .inr false
    let e := compress T φ
    refine ⟨e.witnesses,specialize a e.poly,fun v => ?_⟩
    simp_rw [specialize_eval]
    exact (hφ v).symm.trans (compress_iff T φ (Sum.elim v (Fractions.polynomialParams a)) rfl).symm
  · rintro ⟨m,P,hP⟩
    obtain ⟨t,ht⟩ := term_with_coefficients P
    let φ : EFormula (Fin n ⊕ Polynomial k) := ⟨m,.eqn t 0⟩
    apply ((PolynomialCodes.presentation (k := k)).realize_ce id φ).of_eq
    intro v
    rw [hP]
    change (∃ w : Fin m → Polynomial k, _) ↔ _
    apply exists_congr
    intro w
    simp [φ,MatrixFormula.Realize,ht]

end
end Fpt.Demeyer
