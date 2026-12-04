import Fpt.Section02.ArithmeticModel
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The real-valued normalization in Definition 2.11, along with the
exact image of the ring-formula domain under this map. -/
namespace Fpt.Arithmetic
noncomputable section
variable {p ℓ Q : ℕ} [hp : Fact p.Prime] {Φ : BinaryFormula} {F : EFormula (Fin 3)}
variable {k : Type} [Field k] [Finite k] [CharP k p]

/-- Additive valuation normalized by (p^d), on the multiplicative group. -/
def eta (p d : ℕ) (P : Place k) (z : (RatFunc k)ˣ) : ℝ :=
  -(WithZero.log (P.val z) : ℤ) / (p:ℝ)^d

omit hp [Finite k] [CharP k p] in
theorem eta_mul (d : ℕ) (P : Place k) (a b : (RatFunc k)ˣ) :
    eta p d P (a*b)=eta p d P a+eta p d P b := by
  have ha : P.val (a : RatFunc k) ≠ 0 := (_root_.map_ne_zero P.val).mpr a.ne_zero
  have hb : P.val (b : RatFunc k) ≠ 0 := (_root_.map_ne_zero P.val).mpr b.ne_zero
  simp only [eta,Units.val_mul,map_mul,WithZero.log_mul ha hb,Int.cast_add]
  ring

omit [Finite k] [CharP k p] in
theorem Marked.eta_of_value {u : RatFunc k} {d n : ℕ} {P : Place k} (mark : Marked p Q u d P)
    (z : (RatFunc k)ˣ) (he : P.val z=P.val (g Q u)^n) : eta p d P z=n := by
  have hpn : (p:ℝ)≠0 := by exact_mod_cast hp.out.ne_zero
  rw [eta,he,mark.value,WithZero.log_pow,WithZero.log_exp]
  simp only [nsmul_eq_mul,Int.cast_mul,Int.cast_natCast,Int.cast_neg,Nat.cast_pow]
  field_simp
  push_cast
  ring

theorem eta_domain_image (hΦ : IsPolePredicate p ℓ Φ) (hQp : IsPower p Q) (hQ : 25≤Q)
    (hF : IsDirectedFrob p F) {u : RatFunc k} (hu : ¬IsConstant u) {d : ℕ} {P : Place k}
    (mark : Marked p Q u d P) :
    {r : ℝ | ∃ z : (RatFunc k)ˣ, (domain p ℓ Q Φ F).Holds (z : RatFunc k) u ∧ eta p d P z=r} =
      Set.range (fun n : ℕ => (n : ℝ)) := by
  ext r
  constructor
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨n,he⟩ := domain_decode hΦ hQp hQ hF hu mark hz
    exact ⟨n,(mark.eta_of_value z he).symm⟩
  · rintro ⟨n,rfl⟩
    let z := Units.mk0 ((g Q u)^n) (pow_ne_zero _ (g_ne_zero_of_nonconstant hu (by omega)))
    exact ⟨z,domain_canonical hΦ hQp (by omega) hF hu n,mark.eta_of_value z (map_pow ..)⟩

end
end Fpt.Arithmetic
