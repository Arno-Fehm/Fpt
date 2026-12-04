import Fpt.References.MilneConstant.ShaWeilCoordinates
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Torsion.Structure

/-! Over separably closed geometric constants, the prime-to-characteristic
torsion does not increase when we pass to the geometric generic field. -/
namespace Fpt.MilneConstant.ShaTate
open WeierstrassCurve WeierstrassCurve.Affine
open scoped WeierstrassCurve.Affine
noncomputable section
attribute [local instance] Classical.decEq

variable {k B : Type*} [Field k] [dk : DecidableEq k] [IsSepClosed k]
    [Field B] [dB : DecidableEq B] [IsSepClosed B] [Algebra k B]
variable (W : WeierstrassCurve k) [W.IsElliptic] (N : ℕ) [NeZero N]

def extendConstantPoint (b : Type*) [Field b] [DecidableEq b] [Algebra k b] :
    W.toAffine.Point →+ (W⁄b).toAffine.Point :=
  (Point.baseChange (W':=W.toAffine) k b).comp (Point.equivBaseChangeSelf W.toAffine).toAddMonoidHom

theorem extendConstantPoint_injective : Function.Injective (extendConstantPoint W B) :=
  (Point.map_injective (W':=W.toAffine) (Algebra.ofId k B)).comp (Point.equivBaseChangeSelf W.toAffine).injective

def torsionBaseChange (b : Type*) [Field b] [DecidableEq b] [Algebra k b] :
    Submodule.torsionBy ℤ W.toAffine.Point (N:ℤ) →+
      Submodule.torsionBy ℤ (W⁄b).toAffine.Point (N:ℤ) :=
  let u := extendConstantPoint W b
  { toFun := fun x => ⟨u x.val, by
      change (N:ℤ) • u x.val = 0
      rw [← map_zsmul, show (N:ℤ) • x.val = 0 from x.property, map_zero]⟩
    map_zero' := Subtype.ext (map_zero u)
    map_add' x y := Subtype.ext (map_add u x.val y.val) }

theorem torsionBaseChange_bijective (hN : (N:k) ≠ 0) : Function.Bijective (torsionBaseChange W N B) := by
  have hd : dk = Classical.decEq k := Subsingleton.elim _ _
  have hb : dB = Classical.decEq B := Subsingleton.elim _ _
  subst dk
  subst dB
  have inj := (Point.map_injective (W':=W.toAffine) (Algebra.ofId k B)).comp
    (Point.equivBaseChangeSelf W.toAffine).injective
  have hB : (N:B) ≠ 0 := by
    simpa only [map_natCast] using (map_ne_zero (algebraMap k B)).mpr hN
  obtain ⟨a⟩ := W.torsion_addEquiv_prod N hN
  obtain ⟨b⟩ := (W⁄B).torsion_addEquiv_prod N hB
  letI : Finite (Submodule.torsionBy ℤ W.toAffine.Point (N:ℤ)) := Finite.of_equiv _ a.symm.toEquiv
  letI : Finite (Submodule.torsionBy ℤ (W⁄B).toAffine.Point (N:ℤ)) := Finite.of_equiv _ b.symm.toEquiv
  exact (Nat.bijective_iff_injective_and_card _).mpr
    ⟨fun _ _ h => Subtype.ext (inj (congrArg Subtype.val h)), Nat.card_congr (a.trans b.symm).toEquiv⟩

def torsionBaseChangeEquiv (hN : (N:k) ≠ 0) :
    Submodule.torsionBy ℤ W.toAffine.Point (N:ℤ) ≃+
      Submodule.torsionBy ℤ (W⁄B).toAffine.Point (N:ℤ) :=
  AddEquiv.ofBijective _ (torsionBaseChange_bijective (B:=B) W N hN)

end
end Fpt.MilneConstant.ShaTate
