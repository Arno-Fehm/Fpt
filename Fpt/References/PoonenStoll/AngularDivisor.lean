import Fpt.References.PoonenStoll.AngularTwisted

/-! Angular evaluation at a point-supported divisor. A rational divisor
on the torsor gives an equivariant homomorphism on rational functions
which is multiplication by its degree on the constants. -/

namespace Fpt.PoonenStoll.EllipticFunction
open Fpt.Kummer Fpt.EllipticGalois WeierstrassCurve WeierstrassCurve.Affine
open scoped WeierstrassCurve.Affine
noncomputable section
attribute [local instance] Classical.decEq
set_option maxHeartbeats 1100000
variable {k : Type} [Field k] (W : WeierstrassCurve k) [W.IsElliptic]
local notation "S" => SeparableClosure k
local notation "V" => (W.toAffine⁄S)
variable (z : cocycles (Gal(SeparableClosure k/k)) (Points W (SeparableClosure k)))
include W z

theorem atTorsorPoint_covariant (P : Points W S) (σ : Gal(S/k))
    (f : (torsorFunctionFieldAction W z).Functions) :
    atTorsorPoint W z (z.val σ + σ • P) (σ • f) = σ • atTorsorPoint W z P f := by
  let : (V).IsElliptic := inferInstanceAs (W.map (algebraMap k S)).IsElliptic
  let Q : Points W S := z.val σ + σ • P
  let U : Points W S := -(z.val σ)
  have he : Q + U = σ • P := by dsimp [Q,U]; abel
  have tr := (DFunLike.congr_fun (translateFunction_add V Q U) (coefficientEquiv W σ f.toMul.val)).symm
  let eq : translateFunction V Q (twistedAction W z σ f.toMul.val) =
      coefficientEquiv W σ (translateFunction V P f.toMul.val) :=
    tr.trans <| (congrArg (fun R : Points W S => translateFunction V R (coefficientEquiv W σ f.toMul.val)) he).trans
      (coefficient_translate W σ P f.toMul.val).symm
  exact congrArg Additive.ofMul (Units.ext ((congrArg (AngularComponent.functionLeading V) eq).trans
    (leading_coefficientEquiv W σ (translateFunction V P f.toMul.val))))

/-- Evaluate at all terms of a divisor with their signed multiplicities. -/
def atTorsorDivisor : Divisor.Divisors z →+ ((torsorFunctionFieldAction W z).Functions →+ Brauer.Scalars k) :=
  FreeAbelianGroup.lift (atTorsorPoint W z)

@[simp] theorem atTorsorDivisor_point (P : Points W S) :
    atTorsorDivisor W z (Divisor.point z P) = atTorsorPoint W z P := FreeAbelianGroup.lift_apply_of _ _

@[elab_as_elim] private theorem divisor_induction {motive : Divisor.Divisors z → Prop} (D : Divisor.Divisors z)
    (zero : motive 0) (of : ∀ P, motive (Divisor.point z P))
    (neg : ∀ P, motive (Divisor.point z P) → motive (-Divisor.point z P))
    (add : ∀ D E, motive D → motive E → motive (D + E)) : motive D :=
  FreeAbelianGroup.induction_on D zero of neg add

theorem atTorsorDivisor_covariant (D : Divisor.Divisors z) (σ : Gal(S/k))
    (f : (torsorFunctionFieldAction W z).Functions) :
    atTorsorDivisor W z (σ • D) (σ • f) = σ • (atTorsorDivisor W z D f) := by
  induction D using divisor_induction W z with
  | zero => simp
  | of P =>
    change atTorsorDivisor W z (σ • Divisor.point z P) (σ • f) = σ • (atTorsorDivisor W z (Divisor.point z P) f)
    rw [Divisor.smul_point, atTorsorDivisor_point, atTorsorDivisor_point, atTorsorPoint_covariant]
  | neg P h => simp only [smul_neg, map_neg, AddMonoidHom.neg_apply, h]
  | add D E hD hE => simp only [smul_add, map_add, AddMonoidHom.add_apply, hD, hE]

theorem atTorsorDivisor_constant (D : Divisor.Divisors z) (c : Brauer.Scalars k) :
    atTorsorDivisor W z D ((torsorFunctionFieldAction W z).constants c) = Divisor.degree z D • c := by
  induction D using divisor_induction W z with
  | zero => simp
  | of P =>
    change atTorsorDivisor W z (Divisor.point z P) _ = Divisor.degree z (Divisor.point z P) • c
    simp
  | neg P _ =>
    change atTorsorDivisor W z (-Divisor.point z P) _ = Divisor.degree z (-Divisor.point z P) • c
    simp
  | add D E hD hE => simp only [map_add, AddMonoidHom.add_apply, hD, hE, add_zsmul]

theorem atTorsorDivisor_equivariant (D : Divisor.Divisors z) (fixed : ∀ σ : Gal(S/k), σ • D = D)
    (σ : Gal(S/k)) (f : (torsorFunctionFieldAction W z).Functions) :
    atTorsorDivisor W z D (σ • f) = σ • (atTorsorDivisor W z D f) := by
  simpa only [fixed σ] using atTorsorDivisor_covariant W z D σ f

end
end Fpt.PoonenStoll.EllipticFunction
