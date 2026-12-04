import Fpt.References.PoonenStoll.AngularComponent
import Fpt.References.PoonenStoll.OriginCoefficients
import Fpt.References.PoonenStoll.TorsorFunctions

/-! For an elliptic curve over a field, angular component at its rational
origin splits the inclusion of constant units equivariantly. In particular
the corresponding map on continuous Brauer classes is injective. -/

namespace Fpt.PoonenStoll.EllipticFunction
noncomputable section
open WeierstrassCurve WeierstrassCurve.Affine Polynomial Filter
open scoped Topology Polynomial.Bivariate WeierstrassCurve.Affine nonZeroDivisors

variable {k : Type*} [Field k] (W : WeierstrassCurve k)
local notation "Ks" => SeparableClosure k
local notation "G" => Gal(SeparableClosure k/k)
local notation "V" => (W.toAffine⁄(SeparableClosure k))
local notation "R" => WeierstrassCurve.Affine.CoordinateRing (W.toAffine⁄(SeparableClosure k))
local notation "F" => WeierstrassCurve.Affine.FunctionField (W.toAffine⁄(SeparableClosure k))

private theorem coefficients_fixed_near_one (p : Ks[X]) :
    ∀ᶠ σ : G in 𝓝 1, p.map σ.toRingHom = p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    filter_upwards [hp, hq] with σ hp hq
    rw [Polynomial.map_add, hp, hq]
  | monomial n c =>
    have hc : ∀ᶠ σ : G in 𝓝 1, σ c = c :=
      (stabilizer_isOpen_of_isIntegral (K := k) c).mem_nhds (one_smul G c)
    filter_upwards [hc] with σ h
    rw [Polynomial.map_monomial]
    exact congrArg (monomial n) h

private theorem coefficientChart_polynomial (σ : G) (p : Ks[X]) :
    coefficientChart W σ (algebraMap Ks[X] R p) = algebraMap Ks[X] R (p.map σ.toRingHom) := by
  change coefficientChart W σ (AdjoinRoot.of (V).polynomial p) = AdjoinRoot.of (V).polynomial _
  simp only [coefficientChart, AdjoinRoot.coe_mapRingEquiv, AdjoinRoot.map_of]
  rfl

private theorem coefficientChart_y (σ : G) :
    coefficientChart W σ (CoordinateRing.mk V Y) = CoordinateRing.mk V Y := by
  change coefficientChart W σ (AdjoinRoot.root (V).polynomial) = AdjoinRoot.root (V).polynomial
  simp only [coefficientChart, AdjoinRoot.coe_mapRingEquiv, AdjoinRoot.map_root]

private theorem chart_fixed_near_one (u : R) :
    ∀ᶠ σ : G in 𝓝 1, coefficientChart W σ u = u := by
  obtain ⟨p,q,rfl⟩ := CoordinateRing.exists_smul_basis_eq u
  filter_upwards [coefficients_fixed_near_one p, coefficients_fixed_near_one q] with σ hp hq
  simp only [Algebra.smul_def, map_add, map_mul, map_one, coefficientChart_polynomial,
    coefficientChart_y, hp, hq]

/-- Every geometric rational function has an open stabilizer under the
coefficient action: the numerator and denominator use finitely many
separable algebraic coefficients. -/
theorem coefficient_open_stabilizer (f : F) :
    IsOpen {σ : G | coefficientEquiv W σ f = f} := by
  let H : Subgroup G := {
    carrier := {σ : G | coefficientAction W σ f = f}
    one_mem' := by simp
    mul_mem' := by
      intro a b ha hb
      change coefficientAction W (a*b) f = f
      rw [map_mul]
      exact (congrArg (coefficientAction W a) hb).trans ha
    inv_mem' := by
      intro a ha
      change coefficientAction W a⁻¹ f = f
      have h := congrArg (coefficientAction W a⁻¹) ha
      change (coefficientAction W a⁻¹ * coefficientAction W a) f = coefficientAction W a⁻¹ f at h
      rw [← map_mul, inv_mul_cancel, map_one] at h
      exact h.symm }
  apply H.isOpen_of_mem_nhds (g := 1)
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective R f
  filter_upwards [chart_fixed_near_one W a, chart_fixed_near_one W b] with σ ha hb
  change coefficientEquiv W σ (_ / _) = _
  rw [map_div₀, coefficientEquiv, IsFractionRing.ringEquivOfRingEquiv_algebraMap,
    IsFractionRing.ringEquivOfRingEquiv_algebraMap, ha, hb]

/-- Galois descent on an elliptic function field with a rational origin. -/
def untwistedModel : Brauer.FunctionFieldAction k F where
  act := coefficientAction W
  on_constants := coefficientEquiv_constant W
  open_stabilizer := coefficient_open_stabilizer W

theorem leading_coefficientEquiv (σ : G) (f : F) :
    AngularComponent.functionLeading V (coefficientEquiv W σ f) =
      σ (AngularComponent.functionLeading V f) := by
  have h : (AngularComponent.functionLeading V).comp (coefficientEquiv W σ).toMonoidHom =
      σ.toRingHom.toMonoidHom.comp (AngularComponent.functionLeading V) := by
    apply IsLocalization.monoidHom_ext (nonZeroDivisors R)
    apply MonoidHom.ext
    intro u
    change AngularComponent.functionLeading V (coefficientEquiv W σ (algebraMap R F u)) =
      σ (AngularComponent.functionLeading V (algebraMap R F u))
    rw [coefficientEquiv, IsFractionRing.ringEquivOfRingEquiv_algebraMap,
      AngularComponent.functionLeading_coord, AngularComponent.functionLeading_coord]
    exact AngularComponent.coordLeading_semilinear V V σ.toRingHom (coefficientChart W σ).toRingHom
      (coefficientChart_polynomial W σ) (coefficientChart_y W σ) _
  exact DFunLike.congr_fun h f

/-- The scalar retraction on the coefficient module of nonzero rational functions. -/
def originScalars : (untwistedModel W).Functions →+ Brauer.Scalars k :=
  (AngularComponent.atOrigin V).toAdditive

theorem originScalars_equivariant (σ : G) (f : (untwistedModel W).Functions) :
    originScalars W (σ • f) = σ • originScalars W f :=
  congrArg Additive.ofMul (Units.ext (leading_coefficientEquiv W σ f.toMul.val))

@[simp] theorem originScalars_constant (c : Brauer.Scalars k) :
    originScalars W ((untwistedModel W).constants c) = c :=
  congrArg Additive.ofMul (AngularComponent.atOrigin_scalar V c.toMul)

/-- Specialization of Brauer classes via angular component at the rational origin. -/
def originHTwo : Connecting.hTwo G (untwistedModel W).Functions →+ Brauer.Group k :=
  Connecting.mapHTwo (ContinuousMonoidHom.id _) (originScalars W) continuous_of_discreteTopology
    (originScalars_equivariant W)

theorem originHTwo_leftInverse : Function.LeftInverse (originHTwo W) (untwistedModel W).constantHTwo := by
  intro x
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective
    (Connecting.differential : C(G,Brauer.Scalars k) →+ Connecting.twoCocycles G (Brauer.Scalars k)).range x
  apply congrArg (QuotientAddGroup.mk' _)
  apply Subtype.ext
  exact ContinuousMap.ext fun s => originScalars_constant W (z.val s)

theorem constantHTwo_injective : Function.Injective (untwistedModel W).constantHTwo :=
  (originHTwo_leftInverse W).injective

end
end Fpt.PoonenStoll.EllipticFunction
