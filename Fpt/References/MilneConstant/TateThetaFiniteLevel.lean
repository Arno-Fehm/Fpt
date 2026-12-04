import Fpt.References.MilneConstant.TateThetaLevel
import Fpt.References.MilneConstant.TateBilinearTower

/-! The finite theta pairing on the torsion levels of the additive Tate module. -/

namespace Fpt.MilneConstant

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory MonObj Scheme.Modules

universe u
noncomputable section
set_option quotPrecheck false

variable {k : Type u} [Field k]
variable (A : Over (Spec (.of k))) [GrpObj A] [IsAbelianVariety A]
variable (M : A.left.Modules) [M.IsInvertible]

local notation "G" => Additive (𝟙_ (Over (Spec (.of k))) ⟶ A)
local notation "V" => Additive kˣ

/-- Convert between the additive Tate torsion level and the geometric group of torsion sections. -/
def thetaAtLevel (n m : ℕ) (hm : m = 2^n) (x : torsionLevel 2 G n) : thetaTorsion A m :=
  ⟨x.val.toMul, by
    change x.val.toMul ^ m = 1
    rw [hm]
    have h := congrArg Additive.toMul
      (show (2 : ℤ)^n • x.val = 0 from x.property)
    change x.val.toMul ^ ((2 : ℤ)^n) = 1 at h
    exact_mod_cast h⟩

/-- The theta pairing value in the finite torsion level of the field units. -/
def thetaFiniteValue (n m : ℕ) (hm : m = 2^n) (x y : torsionLevel 2 G n) :
    torsionLevel 2 V n :=
  let e := thetaBilinear (thetaTorsion A m) M m (fun w => w.property)
  let c := e (thetaAtLevel A n m hm x) (thetaAtLevel A n m hm y)
  ⟨Additive.ofMul c, by
    subst m
    change c ^ ((2 : ℤ)^n) = 1
    have h := thetaBilinear_pow_eq_one (thetaTorsion A (2^n)) M (2^n) (fun w => w.property)
      (thetaAtLevel A n (2^n) rfl x) (thetaAtLevel A n (2^n) rfl y)
    exact_mod_cast h⟩

theorem thetaFiniteValue_eq (n m m' : ℕ) (hm : m = 2^n) (hm' : m' = 2^n)
    (x y : torsionLevel 2 G n) :
    thetaFiniteValue A M n m hm x y = thetaFiniteValue A M n m' hm' x y := by
  have h : m = m' := hm.trans hm'.symm
  cases h
  rfl

/-- The theta pairing on the `n`th finite level is biadditive. -/
def thetaFiniteAddPairing (n : ℕ) :
    torsionLevel 2 G n →+ torsionLevel 2 G n →+ torsionLevel 2 V n where
  toFun x :=
    { toFun y := thetaFiniteValue A M n (2^n) rfl x y
      map_zero' := by
        apply Subtype.ext
        apply Additive.toMul.injective
        change thetaBilinear (thetaTorsion A (2^n)) M (2^n) (fun w => w.property)
          (thetaAtLevel A n (2^n) rfl x) 1 = 1
        exact map_one _
      map_add' y z := by
        apply Subtype.ext
        apply Additive.toMul.injective
        change thetaBilinear (thetaTorsion A (2^n)) M (2^n) (fun w => w.property)
          (thetaAtLevel A n (2^n) rfl x)
          (thetaAtLevel A n (2^n) rfl y * thetaAtLevel A n (2^n) rfl z) = _
        exact map_mul _ _ _ }
  map_zero' := by
    apply AddMonoidHom.ext
    intro y
    apply Subtype.ext
    apply Additive.toMul.injective
    change thetaBilinear (thetaTorsion A (2^n)) M (2^n) (fun w => w.property)
      1 (thetaAtLevel A n (2^n) rfl y) = 1
    exact DFunLike.congr_fun (map_one (thetaBilinear (thetaTorsion A (2^n)) M (2^n)
      (fun w => w.property))) (thetaAtLevel A n (2^n) rfl y)
  map_add' x y := by
    apply AddMonoidHom.ext
    intro z
    apply Subtype.ext
    apply Additive.toMul.injective
    change thetaBilinear (thetaTorsion A (2^n)) M (2^n) (fun w => w.property)
      (thetaAtLevel A n (2^n) rfl x * thetaAtLevel A n (2^n) rfl y)
      (thetaAtLevel A n (2^n) rfl z) = _
    exact DFunLike.congr_fun (map_mul (thetaBilinear (thetaTorsion A (2^n)) M (2^n)
      (fun w => w.property)) (thetaAtLevel A n (2^n) rfl x) (thetaAtLevel A n (2^n) rfl y))
      (thetaAtLevel A n (2^n) rfl z)

theorem thetaAtLevel_transition (n : ℕ) (x : torsionLevel 2 G (n + 1)) :
    thetaAtLevel A n (2^n) rfl (torsionLevelTransition 2 x) =
      thetaTorsionTransition A 2 (2^n)
        (thetaAtLevel A (n + 1) (2 * 2^n) (pow_succ' 2 n).symm x) := by
  apply Subtype.ext
  change x.val.toMul ^ (2 : ℤ) = x.val.toMul ^ (2 : ℕ)
  rfl

end
end Fpt.MilneConstant
