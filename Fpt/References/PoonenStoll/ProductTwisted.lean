import Fpt.References.PoonenStoll.ProductSemilinear
import Fpt.References.PoonenStoll.ProductSupport
import Fpt.References.PoonenStoll.OriginTwisted

/-! The semilinear action on the function field of the product of two
elliptic torsors. Both projections intertwine their actual descent
actions and every rational function has open stabilizer. -/

namespace Fpt.PoonenStoll.ProductPullback
open WeierstrassCurve WeierstrassCurve.Affine EllipticFunction Fpt.EllipticGalois Fpt.Kummer
open scoped WeierstrassCurve.Affine
noncomputable section
attribute [local instance] Classical.decEq
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 180000
set_option quotPrecheck false
variable {k : Type} [Field k] (W : WeierstrassCurve k) [W.IsElliptic]
local notation "S" => SeparableClosure k
local notation "G" => Gal(SeparableClosure k/k)
local notation "V" => (W.toAffine⁄(SeparableClosure k))
local notation "F" => (W.toAffine⁄(SeparableClosure k)).FunctionField
local notation "M" => ProductField (W.toAffine⁄(SeparableClosure k))
variable (x y : cocycles Gal(SeparableClosure k/k) (Points W (SeparableClosure k)))
local instance : (V).IsElliptic := inferInstanceAs (W.map (algebraMap k S)).IsElliptic

private theorem baseModel_stable (σ : G) : (V).map σ.toRingHom = V := by
  change (W.map (algebraMap k S)).map σ.toRingHom = W.map (algebraMap k S)
  rw [WeierstrassCurve.map_map]
  exact congrArg W.map (RingHom.ext σ.commutes)

private theorem extend_semilinear (σ : G) (f : F) :
    extendFunction V σ.toRingHom (baseModel_stable W σ) f = coefficientEquiv W σ f := by
  have eq : extendFunction V σ.toRingHom (baseModel_stable W σ) = (coefficientEquiv W σ).toRingHom := by
    apply EllipticFunction.ringHom_ext V
    · exact fun a => (extendFunction_constant V _ _ a).trans (coefficientEquiv_constant W σ a).symm
    · exact (extendFunction_x V _ _).trans (coefficientEquiv_x W σ).symm
    · exact (extendFunction_y V _ _).trans (coefficientEquiv_y W σ).symm
  exact DFunLike.congr_fun eq f

private def raw (σ : G) : M →+* M :=
  translatedLift V σ.toRingEquiv (baseModel_stable W σ) (twistedAction W x σ)
    (twistedAction_constant W x σ) (-y.val σ)

theorem raw_first (σ : G) (f : F) : raw W x y σ (first V f) = first V (twistedAction W x σ f) :=
  translatedLift_first V _ _ _ _ _ f

theorem raw_second (σ : G) (f : F) : raw W x y σ (second V f) = second V (twistedAction W y σ f) :=
  (translatedLift_second V _ _ _ _ _ f).trans <|
    congrArg (fun u => second V (translateFunction V (-y.val σ) u)) (extend_semilinear W σ f)

def productDescent : G →* (M ≃+* M) :=
  actionOfFactors V (twistedAction W x) (twistedAction W y) (raw W x y) (raw_first W x y) (raw_second W x y)

theorem productDescent_first (σ : G) (f : F) : productDescent W x y σ (first V f) = first V (twistedAction W x σ f) :=
  raw_first W x y σ f

theorem productDescent_second (σ : G) (f : F) : productDescent W x y σ (second V f) = second V (twistedAction W y σ f) :=
  raw_second W x y σ f

private theorem fixed_injection {Γ A B : Type*} [TopologicalSpace Γ]
    (ρ : Γ → A → A) (τ : Γ → B → B) (j : A → B) (inj : Function.Injective j)
    (hj : ∀ g u, τ g (j u) = j (ρ g u)) (u : A) (ho : IsOpen {g : Γ | ρ g u = u}) :
    IsOpen {g : Γ | τ g (j u) = j u} := by
  have eq : {g : Γ | τ g (j u) = j u} = {g : Γ | ρ g u = u} :=
    Set.ext fun g => (show τ g (j u) = j u ↔ ρ g u = u by rw [hj,inj.eq_iff])
  exact eq.symm ▸ ho

def productGeometricAlgebra : Algebra S M := ((first V).comp (algebraMap S F)).toAlgebra
local instance : Algebra S M := productGeometricAlgebra W

def productFunctionFieldAction : Brauer.FunctionFieldAction k M where
  act := productDescent W x y
  on_constants σ c := (productDescent_first W x y σ _).trans (congrArg (first V) (twistedAction_constant W x σ c))
  open_stabilizer u := open_stabilizers_of_factors V (productDescent W x y)
    (fun f => fixed_injection _ _ (first V) (first V).injective (productDescent_first W x y) f
      ((torsorFunctionFieldAction W x).open_stabilizer f))
    (fun f => fixed_injection _ _ (second V) (second V).injective (productDescent_second W x y) f
      ((torsorFunctionFieldAction W y).open_stabilizer f)) u

end
end Fpt.PoonenStoll.ProductPullback
