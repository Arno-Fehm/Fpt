import Fpt.References.PoonenStoll.AngularGalois
import Fpt.References.PoonenStoll.OriginTwisted
import Fpt.References.PoonenStoll.OriginLocalisation

/-! At a rational point of a locally trivial genus-one torsor, translation
conjugates twisted Galois descent to ordinary coefficient descent. Angular
component there gives a left inverse on the Brauer group of constants. -/

namespace Fpt.PoonenStoll.EllipticFunction
noncomputable section
open Fpt.Kummer Fpt.EllipticGalois WeierstrassCurve WeierstrassCurve.Affine
open scoped WeierstrassCurve.Affine
attribute [local instance] Classical.decEq

variable {k : Type} [Field k] (W : WeierstrassCurve k) [W.IsElliptic]
local instance : ((W.toAffine⁄(SeparableClosure k))).IsElliptic := inferInstanceAs (W.map (algebraMap k (SeparableClosure k))).IsElliptic

variable (z : cocycles (Gal(SeparableClosure k/k)) (Points W (SeparableClosure k)))
variable (P : Points W (SeparableClosure k))
include W z P

/-- Translation by a geometric point intertwines coefficient descent with
twisted descent when the point moves by the torsor action. -/
theorem translate_twistedPoint (σ : Gal(SeparableClosure k/k))
    (f : WeierstrassCurve.Affine.FunctionField (W.toAffine⁄(SeparableClosure k))) :
    translateFunction (W.toAffine⁄(SeparableClosure k)) (z.val σ + σ • P) (twistedAction W z σ f) =
      coefficientEquiv W σ (translateFunction (W.toAffine⁄(SeparableClosure k)) P f) := by
  have h : (z.val σ + σ • P) + -(z.val σ) = σ • P := by abel
  let V := W.toAffine⁄(SeparableClosure k)
  let f' := coefficientEquiv W σ f
  exact (congrArg (fun m : V.toAffine.FunctionField →ₐ[SeparableClosure k] V.toAffine.FunctionField =>
    m f') (translateFunction_add V (z.val σ + σ • P) (-(z.val σ)))).symm.trans
      ((congrArg (fun Q => translateFunction V Q f') h).trans (coefficient_translate W σ P f).symm)

/-- In coordinates centered at a rational point of the torsor, descent fixes
the elliptic origin and acts only on the coefficients. -/
theorem translate_fixedPoint (hP : Divisor.IsFixedPoint z P) (σ : (Gal(SeparableClosure k/k))) (f : (WeierstrassCurve.Affine.FunctionField (W.toAffine⁄(SeparableClosure k)))) :
    translateFunction (W.toAffine⁄(SeparableClosure k)) P (twistedAction W z σ f) =
      coefficientEquiv W σ (translateFunction (W.toAffine⁄(SeparableClosure k)) P f) := by
  simpa only [hP σ] using translate_twistedPoint W z P σ f

/-- Multiplicative leading coefficient at a geometric point of the torsor. -/
def atTorsorPoint : (torsorFunctionFieldAction W z).Functions →+ Brauer.Scalars k :=
  ((AngularComponent.atOrigin (W.toAffine⁄(SeparableClosure k))).comp
    (Units.map (translateFunction (W.toAffine⁄(SeparableClosure k)) P).toRingHom.toMonoidHom)).toAdditive

theorem atTorsorPoint_twisted (σ : Gal(SeparableClosure k/k))
    (f : (torsorFunctionFieldAction W z).Functions) :
    atTorsorPoint W z (z.val σ + σ • P) (σ • f) = σ • atTorsorPoint W z P f := by
  apply congrArg Additive.ofMul
  apply Units.ext
  change AngularComponent.functionLeading (W.toAffine⁄(SeparableClosure k))
      (translateFunction (W.toAffine⁄(SeparableClosure k)) (z.val σ + σ • P) (twistedAction W z σ f.toMul.val)) =
    σ (AngularComponent.functionLeading (W.toAffine⁄(SeparableClosure k)) (translateFunction (W.toAffine⁄(SeparableClosure k)) P f.toMul.val))
  rw [translate_twistedPoint W z P, leading_coefficientEquiv]

theorem atTorsorPoint_equivariant (hP : Divisor.IsFixedPoint z P) (σ : (Gal(SeparableClosure k/k)))
    (f : (torsorFunctionFieldAction W z).Functions) :
    atTorsorPoint W z P (σ • f) = σ • atTorsorPoint W z P f := by
  simpa only [hP σ] using atTorsorPoint_twisted W z P σ f

/-- A translation that scales a function by a constant gives the same
constant in the angular value at the translated point. -/
theorem atTorsorPoint_add_of_translate (T : Points W (SeparableClosure k))
    (f : (torsorFunctionFieldAction W z).Functions) (c : Brauer.Scalars k)
    (h : translateFunction (W.toAffine⁄(SeparableClosure k)) T f.toMul.val =
      algebraMap (SeparableClosure k)
        (WeierstrassCurve.Affine.FunctionField (W.toAffine⁄(SeparableClosure k))) c.toMul.val *
          f.toMul.val) :
    atTorsorPoint W z (P + T) f = c + atTorsorPoint W z P f := by
  let V := W.toAffine⁄(SeparableClosure k)
  apply congrArg Additive.ofMul
  apply Units.ext
  change AngularComponent.functionLeading V (translateFunction V (P + T) f.toMul.val) =
    c.toMul.val * AngularComponent.functionLeading V (translateFunction V P f.toMul.val)
  have e : translateFunction V (P + T) f.toMul.val =
      translateFunction V P (translateFunction V T f.toMul.val) :=
    DFunLike.congr_fun (translateFunction_add V P T) f.toMul.val
  rw [e, h, map_mul, AlgHom.commutes, map_mul, AngularComponent.functionLeading_scalar]

/-- Evaluate a continuous function cochain at a fixed geometric coordinate. -/
def atTorsorPointCochain
    (f : ContinuousMap (Gal(SeparableClosure k/k)) (torsorFunctionFieldAction W z).Functions) :
    ContinuousMap (Gal(SeparableClosure k/k)) (Brauer.Scalars k) :=
  Connecting.mapOneCochains (ContinuousMonoidHom.id (Gal(SeparableClosure k/k)))
    (atTorsorPoint W z P) continuous_of_discreteTopology f

/-- The scalar defect of evaluating the differential at a geometric point
is the difference between evaluation there and at its Galois translate. -/
theorem atTorsorPoint_differential_defect
    (f : ContinuousMap (Gal(SeparableClosure k/k)) (torsorFunctionFieldAction W z).Functions)
    (g h : Gal(SeparableClosure k/k)) :
    atTorsorPoint W z P ((Connecting.differential f).val (g, h)) -
        (Connecting.differential (atTorsorPointCochain W z P f)).val (g, h) =
      atTorsorPoint W z P (g • f h) - atTorsorPoint W z (z.val g + g • P) (g • f h) := by
  let e := atTorsorPoint W z P
  have cov : atTorsorPoint W z (z.val g + g • P) (g • f h) = g • e (f h) :=
    atTorsorPoint_twisted W z P g (f h)
  change e (f g + g • f h - f (g * h)) - (e (f g) + g • e (f h) - e (f (g * h))) = _
  rw [map_sub, map_add, cov]
  abel

@[simp] theorem atTorsorPoint_constant (c : Brauer.Scalars k) :
    atTorsorPoint W z P ((torsorFunctionFieldAction W z).constants c) = c :=
  congrArg Additive.ofMul (Units.ext ((congrArg (AngularComponent.functionLeading (W.toAffine⁄(SeparableClosure k)))
    ((translateFunction (W.toAffine⁄(SeparableClosure k)) P).commutes c.toMul.val)).trans
      (AngularComponent.functionLeading_scalar (W.toAffine⁄(SeparableClosure k)) c.toMul.val)))

omit P in
/-- Continuous function cochains on the specified torsor. -/
abbrev FunctionCochain :=
  C(Gal(SeparableClosure k/k), (torsorFunctionFieldAction W z).Functions)

omit W z P in
/-- Scalar-valued continuous two-cocycles on the absolute Galois group. -/
abbrev ScalarTwoCocycle :=
  Connecting.twoCocycles Gal(SeparableClosure k/k) (Brauer.Scalars k)

omit P in
/-- The scalar cocycle agrees pointwise with the differential of the function cochain. -/
def IsScalarDifferential (f : FunctionCochain W z)
    (u : ScalarTwoCocycle (k := k)) : Prop :=
  ∀ g h, (torsorFunctionFieldAction W z).constants (u.val (g,h)) =
    (Connecting.differential f).val (g,h)

omit P in
/-- Translation by the specified point scales the function by the given constant. -/
def TranslationScales (T : Points W (SeparableClosure k))
    (f : (torsorFunctionFieldAction W z).Functions) (c : Brauer.Scalars k) : Prop :=
  translateFunction (W.toAffine⁄(SeparableClosure k)) T f.toMul.val =
    algebraMap (SeparableClosure k)
      (WeierstrassCurve.Affine.FunctionField (W.toAffine⁄(SeparableClosure k))) c.toMul.val *
        f.toMul.val

/-- A scalar differential differs from the differential of angular values
by the conjugate of the character of the displacement of the chosen point. -/
theorem scalar_differential_defect_of_translate
    (f : C(Gal(SeparableClosure k/k), (torsorFunctionFieldAction W z).Functions))
    (g h : Gal(SeparableClosure k/k)) (u c : Brauer.Scalars k)
    (hu : (torsorFunctionFieldAction W z).constants u = (Connecting.differential f).val (g,h))
    (R T : Points W (SeparableClosure k))
    (hR : z.val g + g • R = P) (hRT : z.val g + g • (R + T) = z.val g + g • P)
    (hc : translateFunction (W.toAffine⁄(SeparableClosure k)) T (f h).toMul.val =
      algebraMap (SeparableClosure k)
        (WeierstrassCurve.Affine.FunctionField (W.toAffine⁄(SeparableClosure k))) c.toMul.val *
          (f h).toMul.val) :
    u - (Connecting.differential (atTorsorPointCochain W z P f)).val (g,h) = -(g • c) := by
  have e := atTorsorPoint_differential_defect W z P f g h
  have eR := atTorsorPoint_twisted W z R g (f h)
  have eRT := atTorsorPoint_twisted W z (R + T) g (f h)
  rw [hR] at eR
  rw [hRT] at eRT
  rw [← hu, atTorsorPoint_constant, eR, eRT, atTorsorPoint_add_of_translate W z R T (f h) c hc,
    smul_add] at e
  exact e.trans (by abel)

/-- A rational point on the torsor splits the map from the local Brauer group
on its continuous-cochain model. -/
theorem constantHTwo_injective_of_fixedPoint (hP : Divisor.IsFixedPoint z P) :
    Function.Injective (torsorFunctionFieldAction W z).constantHTwo := by
  let retraction := Connecting.mapHTwo (ContinuousMonoidHom.id (Gal(SeparableClosure k/k))) (atTorsorPoint W z P)
    continuous_of_discreteTopology (atTorsorPoint_equivariant W z P hP)
  have split : Function.LeftInverse retraction (torsorFunctionFieldAction W z).constantHTwo := by
    intro x
    obtain ⟨u,rfl⟩ := QuotientAddGroup.mk'_surjective
      (Connecting.differential : C((Gal(SeparableClosure k/k)),Brauer.Scalars k) →+ Connecting.twoCocycles (Gal(SeparableClosure k/k)) (Brauer.Scalars k)).range x
    apply congrArg (QuotientAddGroup.mk' _)
    apply Subtype.ext
    exact ContinuousMap.ext fun s => atTorsorPoint_constant W z P (u.val s)
  exact split.injective

end
end Fpt.PoonenStoll.EllipticFunction
