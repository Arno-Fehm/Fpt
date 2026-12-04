import Fpt.References.MilneConstant.ShaKummerFiniteSpan

/-! The Kummer character of an actual elliptic point over the geometric
constant extension, evaluated on any choice of division points. -/
namespace Fpt.MilneConstant.ShaTate
open AddCommGroup Fpt.CharThree Fpt.EllipticGalois Fpt.Kummer
noncomputable section
attribute [local instance] Classical.decEq

private def halves {A : Type*} [AddCommGroup A] (onto : Function.Surjective fun a:A => (2:ℕ) • a)
    (p : A) : ℕ → A
  | 0 => p
  | n+1 => (onto (halves onto p n)).choose

private theorem halves_succ {A : Type*} [AddCommGroup A] (onto : Function.Surjective fun a:A => (2:ℕ) • a)
    (p : A) (n : ℕ) : (2:ℤ) • halves onto p (n+1) = halves onto p n := by
  change ((2:ℕ):ℤ) • (onto (halves onto p n)).choose = _
  rw [natCast_zsmul]
  exact (onto (halves onto p n)).choose_spec

private theorem halves_pow {A : Type*} [AddCommGroup A] (onto : Function.Surjective fun a:A => (2:ℕ) • a)
    (p : A) (n : ℕ) : (2:ℤ)^n • halves onto p n = p := by
  induction n with
  | zero => simp [halves]
  | succ n ih => rw [pow_succ, mul_smul, halves_succ, ih]

variable (k : Type) {D : Type} [Field k] [CharP k 3] [Field D] [CharP D 3]
    [Algebra k D] [Algebra k (SeparableClosure D)]
local notation "A" => GeometricPoints (constantModel D)
local notation "H" => geometricSubgroup k (E:=D)

def fixedGeometricPoints : AddSubgroup A where
  carrier := {a | ∀ h : H, h.1 • a = a}
  zero_mem' _ := smul_zero _
  add_mem' ha hb h := by rw [smul_add, ha h, hb h]
  neg_mem' ha h := by rw [smul_neg, ha h]

def geometricPointCharacter (p : fixedGeometricPoints k (D:=D)) (h : H) : tateModule 2 A :=
  let onto : Function.Surjective (fun a : A => (2:ℕ) • a) := geometric_doubling 1 0 one_ne_zero
  ⟨fun n => h.val • halves onto p.val n - halves onto p.val n, by
    constructor
    · intro n
      change (2:ℤ)^n • (h.val • halves onto p.val n - halves onto p.val n) = 0
      rw [smul_sub, smul_comm, halves_pow, p.property h, sub_self]
    · intro n
      change (2:ℤ) • (h.val • halves onto p.val (n+1) - halves onto p.val (n+1)) = _
      rw [smul_sub, smul_comm, halves_succ]⟩

/-- Evaluating the character at level n only requires one division point,
independently of all choices in the compatible tower. -/
theorem geometricPointCharacter_at (p : fixedGeometricPoints k (D:=D)) (h : H)
    (n : ℕ) (b : A) (hb : (2:ℤ)^n • b = p.val) :
    (geometricPointCharacter k p h).val n = h.val • b - b := by
  let onto : Function.Surjective (fun a : A => (2:ℕ) • a) := geometric_doubling 1 0 one_ne_zero
  let a := halves onto p.val n
  have : CharP (SeparableClosure D) 3 := charP_of_injective_algebraMap (algebraMap D _).injective 3
  have eq := geometricSubgroup_fixes_torsion k h n (a-b) (by rw [smul_sub, hb, halves_pow, sub_self])
  rw [smul_sub] at eq
  change h.val • a - a = h.val • b - b
  calc
    _ = (h.val • a - h.val • b) + (h.val • b - a) := by abel
    _ = _ := by rw [eq]; abel

theorem exists_geometricPoint_division (p : A) (n : ℕ) : ∃ b : A, (2:ℤ)^n • b = p :=
  ⟨_,halves_pow (show Function.Surjective (fun a : A => (2:ℕ) • a) from geometric_doubling 1 0 one_ne_zero) p n⟩

end
end Fpt.MilneConstant.ShaTate
