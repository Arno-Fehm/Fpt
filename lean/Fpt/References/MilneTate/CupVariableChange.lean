import Fpt.References.FermatsLastTheorem.VariableChangePoints
import Fpt.References.MilneTate.CupElliptic

/-! A rational change of Weierstrass coordinates gives a fully
Galois-equivariant isomorphism on geometric points. It transports both
the elliptic cup and the Kummer image. -/

namespace Fpt.MilneTate.SplitKummer
open WeierstrassCurve WeierstrassCurve.Affine Fpt.EllipticGalois Fpt.Kummer
noncomputable section
attribute [local instance] Classical.decEq

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [DecidableEq L] (E : WeierstrassCurve K)
  [E.IsElliptic] (C : VariableChange K)
local notation "i" => algebraMap K L

def variablePoints : Points (C • E) L ≃+ Points E L :=
  (Point.equivOfEq (map_variableChange (W:=E) (C:=C) (φ:=i)).symm).trans
    (Point.addEquivVariableChange (E.map i) (C.map i))

private theorem variablePoints_some {x y : L} (h : ((C • E).map i).toAffine.Nonsingular x y) :
    ∃ h', variablePoints E C (.some x y h) = (.some ((i (C.u:K))^2*x+i C.r)
      ((i (C.u:K))^3*y+(i (C.u:K))^2*i C.s*x+i C.t) h' : (E.map i).toAffine.Point) := by
  let e := Point.addEquivVariableChange (E.map i) (C.map i)
  let w := (map_variableChange (W:=E) (C:=C) (φ:=i)).symm
  have h₁ := congrArg e (Point.equivOfEq_some w h)
  have h₂ := Point.equivVariableChange_some (E.map i) (C.map i) (w ▸ h)
  exact ⟨_,h₁.trans h₂⟩

private theorem galois_some (W : WeierstrassCurve K) (g : Gal(L/K)) {x y : L}
    (h : (W.map i).toAffine.Nonsingular x y) :
    ∃ h', @SMul.smul (Gal(L/K)) (Points W L) inferInstance g (.some x y h) =
      (.some (g x) (g y) h' : Points W L) := ⟨_,rfl⟩

theorem variablePoints_smul (g : Gal(L/K)) (P : Points (C • E) L) :
    variablePoints E C (g • P) = g • variablePoints E C P := by
  cases P with
  | zero =>
    change variablePoints E C (g • (0 : Points (C • E) L)) = g • variablePoints E C 0
    rw [smul_zero,map_zero,smul_zero]
  | some x y h =>
    obtain ⟨h₁,a⟩ := galois_some (C • E) g h
    obtain ⟨h₂,b⟩ := variablePoints_some E C h₁
    obtain ⟨h₃,c⟩ := variablePoints_some E C h
    obtain ⟨h₄,d⟩ := galois_some E g h₃
    apply ((congrArg (variablePoints E C) a).trans b).trans
    apply Eq.trans _ ((congrArg (fun Q : Points E L => g • Q) c).trans d).symm
    have X : (i (C.u:K))^2*(g x)+i C.r = g ((i (C.u:K))^2*x+i C.r) := by
      simp only [map_add,map_mul,map_pow,g.commutes]
    have Y : (i (C.u:K))^3*(g y)+(i (C.u:K))^2*i C.s*(g x)+i C.t =
        g ((i (C.u:K))^3*y+(i (C.u:K))^2*i C.s*x+i C.t) := by
      simp only [map_add,map_mul,map_pow,g.commutes]
    exact (Point.some.injEq ..).mpr ⟨X,Y⟩

theorem card_two_congr {A B : Type*} [AddCommGroup A] [AddCommGroup B] (e : A ≃+ B) :
    Nat.card (torsionTwo A)=Nat.card (torsionTwo B) := by
  apply Nat.card_congr
  exact e.toEquiv.subtypeEquiv (fun x => show 2 • x=0 ↔ 2 • e x=0 by
    rw [← map_nsmul,← e.map_zero, e.injective.eq_iff])

end
end Fpt.MilneTate.SplitKummer
