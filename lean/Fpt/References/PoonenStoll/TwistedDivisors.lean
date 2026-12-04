import Fpt.References.PoonenStoll.CoefficientDivisors
import Fpt.References.PoonenStoll.HomogeneousSpace
import Fpt.References.PoonenStoll.OriginClassTranslation
import Fpt.References.PoonenStoll.OriginTwisted
import Fpt.References.PoonenStoll.OriginVerticalReduction

/-! Equivariance for descent on rational functions follows by composing
coefficient conjugation with pullback by translation on the geometric curve. -/

namespace Fpt.PoonenStoll.HomogeneousSpace
noncomputable section
open Fpt.Kummer Fpt.EllipticGalois EllipticFunction Divisor PrincipalDivisors
open scoped WeierstrassCurve.Affine
attribute [local instance] Classical.decEq
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
variable {K : Type} [Field K] (W : WeierstrassCurve K) [W.IsElliptic]
local notation "Ks" => SeparableClosure K
local notation "G" => Gal(Ks/K)
local notation "V" => (W.map (algebraMap K Ks))
variable (z : cocycles Gal(SeparableClosure K/K) (Points W (SeparableClosure K)))

/-- In the twisted action, removing the translation leaves ordinary coefficient conjugation. -/
private theorem conjugate_as_pullback (σ : G) (D : Divisors z) :
    pullbackTranslation z (z.val σ) (transport z σ D) = conjugateDivisor W σ D := by
  have h : (pullbackTranslation z (z.val σ)).toAddMonoidHom.comp (transport z σ) =
      conjugateDivisor W σ := by
    apply FreeAbelianGroup.lift_ext
    intro P
    change point z (z.val σ + σ • P - z.val σ) = point z (σ • P)
    rw [add_sub_cancel_left]
  exact DFunLike.congr_fun h D

/-- Build the geometric comparison used in the Brauer diagram from the
translation identity for the canonical function of a principal divisor. -/
def coordinatesOfTranslation
    (ht : ∀ (T : Points W Ks) (D : (abelMap z).ker),
      divisorFunction W z (torsorFunctionFieldAction W z) (pullbackPrincipal z T D) =
        translateClasses V T (divisorFunction W z (torsorFunctionFieldAction W z) D)) :
    TorsorCoordinates W z where
  functions := torsorFunctionFieldAction W z
  on_principal σ D := by
    let Dσ := Connecting.kernelSmul (abelMap z) (abelMap_equivariant z) σ D
    let D₀ := pullbackPrincipal z (z.val σ) Dσ
    have h₀ : D₀.val.val = conjugateDivisor W σ D.val.val :=
      conjugate_as_pullback W z σ D.val.val
    have hσ : pullbackPrincipal z (-(z.val σ)) D₀ = Dσ := by
      apply Subtype.ext
      apply Subtype.ext
      have h : (pullbackTranslation z (-(z.val σ))).toAddMonoidHom.comp
          (pullbackTranslation z (z.val σ)).toAddMonoidHom = AddMonoidHom.id (Divisors z) := by
        apply FreeAbelianGroup.lift_ext
        intro P
        change point z (P - z.val σ - -z.val σ) = point z P
        simp
      exact DFunLike.congr_fun h Dσ.val.val
    let φ := divisorFunction W z (torsorFunctionFieldAction W z)
    have hconj : (φ D₀).toMul = conjugateFunctionClass W σ (φ D).toMul := by
      apply Eq.trans _ (functionClass_conjugate W σ ⟨D.val.val, D.property⟩)
      exact congrArg (fun E => (functionClass (geometricCurve W) E).toMul) (Subtype.ext h₀)
    change (φ Dσ).toMul = _
    rw [← hσ]
    change (divisorFunction W z (torsorFunctionFieldAction W z)
      (pullbackPrincipal z (-(z.val σ)) D₀)).toMul = _
    rw [ht]
    change (translateClasses V (-(z.val σ)) (Additive.ofMul (φ D₀).toMul)).toMul = _
    rw [hconj]
    obtain ⟨f,hf⟩ := (torsorFunctionFieldAction W z).modConstants_surjective
      (divisorFunction W z (torsorFunctionFieldAction W z) D)
    change (translateClasses V (-(z.val σ)) (Additive.ofMul (conjugateFunctionClass W σ
      (divisorFunction W z (torsorFunctionFieldAction W z) D).toMul))).toMul = _
    rw [← hf]
    rfl

end
end Fpt.PoonenStoll.HomogeneousSpace
