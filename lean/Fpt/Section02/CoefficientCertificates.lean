import Fpt.Section02.RationalExpressions
import Fpt.Section02.CoefficientExpansion
import Fpt.References.NormalPresentation

/-! Polynomial certificates for the numerical relation of Lemma 2.29.
The outer variable is T and coefficients are polynomials in the prospective
normal generator B. A certificate records a common P and witnesses for each
Artin–Schreier identity. Clearing denominators makes all checks polynomial. -/
namespace Fpt.CoefficientCertificates
open Polynomial
noncomputable section

abbrev Uni (p : ℕ) := Polynomial (ZMod p)
abbrev Bi (p : ℕ) := Polynomial (Uni p)
def includeT {p : ℕ} : Uni p →+* Bi p := Polynomial.mapRingHom C
def gen (p : ℕ) : Bi p := C X

variable {p : ℕ} [hp : Fact p.Prime]

/-- Outputs of the numerical relation, before evaluating at the parameter u. -/
structure Output (p n : ℕ) where
  minpoly : Uni p
  S : Uni p
  H : Uni p
  num : Fin n → Uni p
  denom : Fin n → Uni p

/-- Auxiliary denominators E,J have prime-field coefficients. The equality
D(T,P) I = J ensures that the substitution in the original expression is
defined after any embedding. -/
def Witnesses {n : ℕ} (Q : ℕ) (r : Fin n → RationalExpression p) (o : Output p n) (P W : Bi p) : Prop :=
    C o.minpoly ∣ includeT o.S - (g Q X - gen p) * (gen p * includeT o.H + (W^p-W)) ∧
    ∀ i, o.denom i ≠ 0 ∧ ∃ E J : Uni p, E ≠ 0 ∧ J ≠ 0 ∧ ∃ I Z : Bi p,
      let A := RationalExpression.valuePoly (r i).num (X : Bi p) P
      let D := RationalExpression.valuePoly (r i).denom (X : Bi p) P
      (C o.minpoly ∣ D*I-includeT J) ∧
      C o.minpoly ∣ (A*includeT (o.denom i) - gen p*includeT (o.num i)*D) * (includeT E)^p
        - D*includeT (o.denom i) * (Z^p - Z*(includeT E)^(p-1))

def Valid {n : ℕ} (Q : ℕ) (r : Fin n → RationalExpression p) (o : Output p n) : Prop :=
  o.S = o.minpoly.comp (g Q X) ∧ ∃ P W : Bi p, Witnesses Q r o P W

variable {k : Type} [Field k] [CharP k p]

/-- Specialize B to b while keeping the outer variable T unchanged. -/
def specializePoly (b : k) : Bi p →+* Polynomial k := Polynomial.mapRingHom (primeEval b)
def atPoint (b : k) (u : RatFunc k) : Bi p →+* RatFunc k :=
  (aeval u).toRingHom.comp (specializePoly b)

@[simp] theorem atPoint_apply (b : k) (u : RatFunc k) (f : Bi p) :
    atPoint b u f = aeval u (specializePoly b f) := rfl
@[simp] theorem atPoint_X (b : k) (u : RatFunc k) : atPoint b u X = u := by
  simp [atPoint,specializePoly]
@[simp] theorem atPoint_gen (b : k) (u : RatFunc k) : atPoint b u (gen p) = RatFunc.C b := by
  simp [atPoint,specializePoly,gen,primeEval]
@[simp] theorem atPoint_include (b : k) (u : RatFunc k) (f : Uni p) :
    atPoint b u (includeT f) = primeEval u f := by
  rw [atPoint_apply,primeEval_as_aeval]
  congr 1
  simp only [specializePoly,includeT,coe_mapRingHom,map_map]
  congr 1
  exact Subsingleton.elim _ _

@[simp] theorem atPoint_coeff (b : k) (u : RatFunc k) (M : Uni p) :
    atPoint b u (C M) = RatFunc.C (primeEval b M) := by simp [atPoint,specializePoly]
theorem specialize_divisibility {b : k} {M : Uni p} (hr : primeEval b M = 0)
    (u : RatFunc k) {A B : Bi p} (h : C M ∣ A-B) : atPoint b u A = atPoint b u B := by
  obtain ⟨f,hf⟩ := h
  have he := congrArg (atPoint b u) hf
  rw [map_sub,map_mul,atPoint_coeff,hr,map_zero,zero_mul,sub_eq_zero] at he
  exact he

theorem primeEval_injective {u : RatFunc k} (hu : ¬IsConstant u) : Function.Injective (primeEval (p := p) u) := by
  intro a b h
  simp only [primeEval_as_aeval] at h
  exact Polynomial.map_injective _ (RingHom.injective _) <|
    (transcendental_iff_injective.mp (transcendental_of_nonconstant hu)) h

theorem primeEval_comp (u : RatFunc k) (f h : Uni p) :
    primeEval u (f.comp h) = primeEval (primeEval u h) f := by
  simp [primeEval,eval₂_comp]

/-- Soundness of the polynomial checks after specializing a common root b.
All components use the same coefficient polynomial P. -/
theorem witnesses_specialize {n Q : ℕ} {r : Fin n → RationalExpression p} {o : Output p n}
    {P W : Bi p} (h : Witnesses Q r o P W) {u : RatFunc k} (hu : ¬IsConstant u) (b : k)
    (hb : primeEval b o.minpoly = 0) (i : Fin n) :
    (r i).Defined u (aeval u (specializePoly b P)) ∧
    asEquivalent p ((r i).value u (aeval u (specializePoly b P)))
       (RatFunc.C b * primeEval u (o.num i) / primeEval u (o.denom i)) := by
  obtain ⟨hD,E,J,hE,hJ,I,Z,hI,hZ⟩ := h.2 i
  let F := atPoint b u
  let y := aeval u (specializePoly b P)
  let A := RationalExpression.valuePoly (r i).num u y
  let D := RationalExpression.valuePoly (r i).denom u y
  have hev (f : Polynomial (Polynomial (ZMod p))) :
      F (RationalExpression.valuePoly f (X : Bi p) P) = RationalExpression.valuePoly f u y := by
    rw [RationalExpression.map_valuePoly]
    rw [show F X = u from atPoint_X b u]
    rfl
  have hn (a : Uni p) (ha : a ≠ 0) : primeEval u a ≠ 0 :=
    (map_ne_zero_iff _ (primeEval_injective hu)).mpr ha
  have ed : D * F I = primeEval u J := by
    have hh := specialize_divisibility hb u hI
    simp only [map_mul, atPoint_include] at hh
    change F (RationalExpression.valuePoly (r i).denom X P) * F I = _ at hh
    rwa [hev] at hh
  have hden : D ≠ 0 := fun hz => (hn J hJ) (by rw [← ed,hz,zero_mul])
  have ez := specialize_divisibility hb u hZ
  change _ = _ at ez
  simp only [map_mul,map_sub,map_pow,atPoint_gen,atPoint_include] at ez
  change (F (RationalExpression.valuePoly (r i).num X P) * _ - _ * F (RationalExpression.valuePoly (r i).denom X P)) *
    _ = F (RationalExpression.valuePoly (r i).denom X P) * _ *
    (F Z ^ p - F Z * _) at ez
  rw [hev,hev] at ez
  change (A * primeEval u (o.denom i) - RatFunc.C b * primeEval u (o.num i) * D) *
    (primeEval u E)^p = D*primeEval u (o.denom i) * (F Z^p-F Z*(primeEval u E)^(p-1)) at ez
  refine ⟨hden, F Z / primeEval u E, ?_⟩
  change A/D - RatFunc.C b * primeEval u (o.num i) / primeEval u (o.denom i) =
    (F Z / primeEval u E)^p - F Z/primeEval u E
  have hpow : (primeEval u E)^p = (primeEval u E)^(p-1) * (primeEval u E) := by
    rw [← pow_succ, Nat.sub_add_cancel hp.out.pos]
  rw [div_pow]
  field_simp [hn E hE,hn _ hD,hden]
  rw [hpow] at ez ⊢
  linear_combination (primeEval u E) * ez

theorem valid_specializes {n Q : ℕ} {r : Fin n → RationalExpression p} {o : Output p n}
    (h : Valid Q r o) {u : RatFunc k} (hu : ¬IsConstant u) (b : k) (hb : primeEval b o.minpoly = 0) :
    ∃ P : Polynomial k, ∀ i, (r i).Defined u (aeval u P) ∧
      asEquivalent p ((r i).value u (aeval u P)) (RatFunc.C b * primeEval u (o.num i) / primeEval u (o.denom i)) := by
  obtain ⟨_,P,W,hw⟩ := h
  exact ⟨_, witnesses_specialize hw hu b hb⟩

theorem generator_test {n Q : ℕ} {r : Fin n → RationalExpression p} {o : Output p n}
    (h : Valid Q r o) {u : RatFunc k} {b : k} (hb : primeEval b o.minpoly = 0)
    (hneq : g Q u ≠ RatFunc.C b) :
    asEquivalent p (primeEval u o.S / (g Q u - RatFunc.C b)) (RatFunc.C b * primeEval u o.H) := by
  obtain ⟨_,P,W,hw⟩ := h
  have he := specialize_divisibility hb u hw.1
  have hg : atPoint b u (g Q X) = g Q u := by rw [g,map_sub,map_pow,atPoint_X,g]
  simp only [map_mul,map_add,map_sub,map_pow,atPoint_gen,atPoint_include,hg] at he
  refine ⟨atPoint b u W, ?_⟩
  have hh : primeEval u o.S / (g Q u - RatFunc.C b) =
      RatFunc.C b * primeEval u o.H + ((atPoint b u W)^p-atPoint b u W) := by
    apply (div_eq_iff (sub_ne_zero.mpr hneq)).mpr
    exact he.trans (mul_comm ..)
  rw [hh,add_sub_cancel_left]

/-- The field equations and the numerical certificate force one common
polynomial for the whole family of Artin–Schreier classes. -/
theorem valid_sound [Finite k] {n Q : ℕ} (hpow : IsPower p Q) (hQ : 5 ≤ Q)
    {r : Fin n → RationalExpression p} {o : Output p n} (h : Valid Q r o)
    {u : RatFunc k} (hu : ¬IsConstant u) (b : k) (z : Fin n → RatFunc k)
    (hgen : asEquivalent p (primeEval u o.S / (g Q u - RatFunc.C b)) (RatFunc.C b * primeEval u o.H))
    (hz : ∀ i, asEquivalent p (z i) (RatFunc.C b * primeEval u (o.num i) / primeEval u (o.denom i))) :
    ∃ P : Polynomial k, ∀ i, (r i).Defined u (aeval u P) ∧ asEquivalent p (z i) ((r i).value u (aeval u P)) := by
  have he : primeEval u o.S = primeEval (g Q u) o.minpoly := by
    rw [h.1,primeEval_comp]
    congr 1
    simp [g,primeEval]
  rw [he] at hgen
  have hb := force_generator_root hpow hQ hu b o.minpoly o.H hgen
  obtain ⟨P,hP⟩ := valid_specializes h hu b hb
  exact ⟨P, fun i => ⟨(hP i).1,asEquivalent_trans (hz i) (asEquivalent_symm (hP i).2)⟩⟩

end
end Fpt.CoefficientCertificates
