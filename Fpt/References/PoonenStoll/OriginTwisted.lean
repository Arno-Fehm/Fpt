import Fpt.References.PoonenStoll.OriginSemilinear
import Fpt.References.PoonenStoll.AngularGalois
import Mathlib.Topology.Algebra.OpenSubgroup

/-! The descent action of the twisted elliptic torsor on its rational
functions. The action on points sends P to z(σ) + σP. Consequently the action
on functions is coefficient transport followed by pullback by translation
by −z(σ). -/
namespace Fpt.PoonenStoll.EllipticFunction
noncomputable section
open Fpt.Kummer Fpt.EllipticGalois WeierstrassCurve WeierstrassCurve.Affine
open scoped WeierstrassCurve.Affine Topology
attribute [local instance] Classical.decEq
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000

variable {k : Type} [Field k] (W : WeierstrassCurve k) [W.IsElliptic]
local notation "Ks" => SeparableClosure k
local notation "G" => Gal(Ks/k)
local notation "V" => (W.toAffine⁄Ks)
local notation "F" => WeierstrassCurve.Affine.FunctionField (W.toAffine⁄Ks)
local instance : (V).IsElliptic := inferInstanceAs (W.map (algebraMap k Ks)).IsElliptic

variable (z : Fpt.Kummer.cocycles Gal(SeparableClosure k/k)
  (Fpt.EllipticGalois.Points W (SeparableClosure k)))

private theorem cocycle_at_one : z.val 1 = 0 := by simpa using z.property.2 1 1

/-- Action on the actual function field obtained by twisting coefficient
transport with the point-valued cocycle of the torsor. -/
def twistedAction : G →* (F ≃+* F) where
  toFun σ := (coefficientEquiv W σ).trans (translateEquiv V (-z.val σ)).toRingEquiv
  map_one' := by
    ext f
    change translateFunction V (-z.val 1) (coefficientAction W 1 f) = f
    rw [cocycle_at_one, neg_zero, map_one]
    exact DFunLike.congr_fun (translateFunction_zero V) f
  map_mul' σ τ := by
    ext f
    change translateFunction V (-z.val (σ*τ)) (coefficientAction W (σ*τ) f) =
      translateFunction V (-z.val σ) (coefficientEquiv W σ (translateFunction V (-z.val τ) (coefficientEquiv W τ f)))
    rw [z.property.2, neg_add, map_mul]
    have hc := coefficient_translate W σ (-z.val τ) (coefficientEquiv W τ f)
    have hn := congrArg (fun Q : Points W Ks =>
      translateFunction V Q (coefficientEquiv W σ (coefficientEquiv W τ f))) (smul_neg σ (z.val τ))
    refine (DFunLike.congr_fun (translateFunction_add V (-z.val σ) (-(σ • z.val τ)))
      (coefficientEquiv W σ (coefficientEquiv W τ f))).trans ?_
    exact congrArg (translateFunction V (-z.val σ)) (hc.trans hn).symm

theorem twistedAction_apply (σ : G) (f : F) :
    twistedAction W z σ f = translateFunction V (-z.val σ) (coefficientEquiv W σ f) := rfl

@[simp] theorem twistedAction_constant (σ : G) (c : Ks) :
    twistedAction W z σ (algebraMap Ks F c) = algebraMap Ks F (σ c) := by
  rw [twistedAction_apply, coefficientEquiv_constant, AlgHom.commutes]

private def stabilizer (f : F) : Subgroup G where
  carrier := {σ | twistedAction W z σ f = f}
  one_mem' := by change twistedAction W z 1 f = f; rw [map_one]; rfl
  mul_mem' {σ τ} hσ hτ := by
    change twistedAction W z (σ*τ) f = f
    rw [map_mul]
    change twistedAction W z σ (twistedAction W z τ f) = f
    exact (congrArg (twistedAction W z σ) hτ).trans hσ
  inv_mem' {σ} h := by
    change twistedAction W z σ⁻¹ f = f
    rw [map_inv]
    exact (twistedAction W z σ).symm_apply_eq.mpr h.symm

/-- For a fixed function, intersect its ordinary coefficient stabilizer with
the open set of automorphisms on which the twisting cocycle vanishes. -/
theorem twisted_open_stabilizer (f : F)
    (hcoeff : IsOpen {σ : G | coefficientEquiv W σ f = f}) :
    IsOpen {σ : G | twistedAction W z σ f = f} := by
  have ho : IsOpen {σ : G | z.val σ = 0} :=
    (isOpen_discrete ({0} : Set (Points W Ks))).preimage z.property.1
  have ho1 : (1 : G) ∈ {σ : G | z.val σ = 0} := cocycle_at_one W z
  have hc1 : (1 : G) ∈ {σ : G | coefficientEquiv W σ f = f} := by
    change coefficientAction W 1 f = f
    rw [map_one]
    rfl
  apply (stabilizer W z f).isOpen_of_mem_nhds (g := 1)
  filter_upwards [ho.mem_nhds ho1, hcoeff.mem_nhds hc1] with σ hσ hfix
  change twistedAction W z σ f = f
  change z.val σ = 0 at hσ
  rw [twistedAction_apply, hσ, neg_zero]
  exact (DFunLike.congr_fun (translateFunction_zero V) (coefficientEquiv W σ f)).trans hfix

/-- The continuous semilinear action on the rational functions of the
torsor represented by `z`, in coordinates on the geometric elliptic curve. -/
def torsorFunctionFieldAction : Brauer.FunctionFieldAction k F where
  act := twistedAction W z
  on_constants := twistedAction_constant W z
  open_stabilizer f := twisted_open_stabilizer W z f (coefficient_open_stabilizer W f)

end
end Fpt.PoonenStoll.EllipticFunction
