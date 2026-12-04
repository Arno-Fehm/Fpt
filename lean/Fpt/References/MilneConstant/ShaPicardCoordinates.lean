import Fpt.References.MilneConstant.ShaMonodromyPicard
import Fpt.References.MilneConstant.ShaKummerCharacterTransition
import Fpt.References.MilneConstant.ShaGeometricCharacter
import WeilConjectures.GroupTheory.TateModuleDual

/-! Comparison of Picard-valued homomorphisms at successive Kummer levels. -/
namespace Fpt.MilneConstant.ShaTate
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme AddCommGroup
open Fpt.CharThree Fpt.EllipticGalois Fpt.Kummer FunctionField

variable {κ : Type} [Field κ] [IsAlgClosed κ] (C : Scheme.{0}) [C.Over (Spec (.of κ))]
  [IsIntegral C] [IsNoetherian C] [IsCurve (C ↘ Spec (.of κ))]
  [SmoothOfRelativeDimension 1 (C ↘ Spec (.of κ))] [IsProper (C ↘ Spec (.of κ))]
local notation "F" => C.functionField
local notation "Ω" => SeparableClosure F

/-- A homomorphism to geometric Picard torsion, represented at each coordinate
by an everywhere unramified Kummer equation with its prescribed generic character. -/
structure PicardCoordinates {U : Type} [AddCommGroup U] (m : ℕ) [NeZero m] [NeZero (m:κ)]
    (ξ : Ω) (χ : U → Galois F → ZMod m) where
  hom : U →+ AddSubgroup.torsionBy (Additive C.Pic) (m:ℤ)
  represent (u : U) : ∃ f : KummerFunction C.div ξ (χ u),
    hom u = ShaExt.geometricUnramifiedPowersEquivPic (K:=κ) C m (NeZero.ne _)
      (QuotientAddGroup.mk' _ f.function)

/-- Compatibility of roots of unity and generic characters suffices for the
transition equality of the two independently constructed Picard homomorphisms. -/
theorem PicardCoordinates.transition {U V : Type} [AddCommGroup U] [AddCommGroup V]
    {m d : ℕ} [NeZero m] [NeZero (m*d)] [NeZero (m:κ)] [NeZero ((m*d:ℕ):κ)]
    {ξ η : Ω} (root : ξ^d = η) (prim : IsPrimitiveRoot η m)
    {χ : U → Galois F → ZMod (m*d)} {ψ : V → Galois F → ZMod m}
    (high : PicardCoordinates (κ:=κ) C (m*d) ξ χ) (low : PicardCoordinates (κ:=κ) C m η ψ)
    (u : U) (v : V) (reduce : ∀ σ, ψ v σ = ((χ u σ).val : ZMod m)) :
    d • (high.hom u).1 = (low.hom v).1 := by
  subst η
  obtain ⟨f,hf⟩ := high.represent u
  obtain ⟨g,hg⟩ := low.represent v
  rw [hf,hg]
  exact compatible_Kummer_picard_classes C (NeZero.ne _) (NeZero.ne _) prim reduce f g

variable {A : Type} [AddCommGroup A]

/-- The transition from the geometric `2^(n+1)`-torsion to the `2^n`-torsion. -/
def doubleTorsion (n : ℕ) (u : JacobianTate.torsion A (n+1)) : JacobianTate.torsion A n :=
  ⟨(2:ℤ) • u.1, by
    change (2:ℤ)^n • ((2:ℤ) • u.1) = 0
    rw [← mul_smul, ← pow_succ]
    exact u.2⟩

/-- A compatible pair of dual elliptic coordinates is one that evaluates
compatibly on doubling a torsion point. -/
def CompatibleDualCoordinates (n : ℕ) (high : JacobianTate.torsion A (n+1) →+ ZMod (2^(n+1)))
    (low : JacobianTate.torsion A n →+ ZMod (2^n)) : Prop :=
  ∀ x, low (doubleTorsion n x) =
    ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ n)) (ZMod (2^n)) (high x)

/-- The inverse system of dual coordinate homomorphisms on the finite elliptic torsion. -/
abbrev dyadicDual (A : Type) [AddCommGroup A] := AddCommGroup.torsionDualLimit 2 A

/-- Assemble compatible homomorphisms on finite coordinates into a homomorphism
from the integral dual system to the integral Tate module of the Picard group. -/
def dyadicDualToTate {B : Type*} [AddCommGroup B]
    (H : (n : ℕ) → (JacobianTate.torsion A n →+ ZMod (2^n)) →+
      AddSubgroup.torsionBy B ((2^n:ℕ):ℤ))
    (compat : ∀ n high low, CompatibleDualCoordinates n high low →
      (2:ℕ) • (H (n+1) high).1 = (H n low).1) :
    dyadicDual A →+ tateModule 2 B where
  toFun u := ⟨fun n => (H n (u.1 n)).1,
    fun n => by
      have h : ((2^n:ℕ):ℤ) • (H n (u.1 n)).1 = 0 := (H n (u.1 n)).2
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using h,
    fun n => by exact_mod_cast compat n _ _ (u.2 n)⟩
  map_zero' := Subtype.ext (funext fun n => congrArg Subtype.val ((H n).map_zero))
  map_add' u v := Subtype.ext (funext fun n => congrArg Subtype.val ((H n).map_add (u.1 n) (v.1 n)))

end
end Fpt.MilneConstant.ShaTate
