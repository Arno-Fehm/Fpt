import Fpt.References.PoonenStoll.BrauerScalars

/-! The restriction attached to a ring embedding evaluates with the
canonical algebra structure on the target's separable closure. -/
namespace Fpt.BrauerReciprocity
open Fpt.PoonenStoll
noncomputable section
variable {K L : Type} [Field K] [Field L]

abbrev closureAlgebra (K L : Type) [Field K] [Field L] [Algebra K L] :
    Algebra K (SeparableClosure L) := inferInstance

theorem closureTower (K L : Type) [Field K] [Field L] [A : Algebra K L] :
    @IsScalarTower K L (SeparableClosure L) A.toSMul (Algebra.toSMul : SMul L _)
      (closureAlgebra K L).toSMul := inferInstance

private def restrictUsing [A : Algebra K L] (B : Algebra K (SeparableClosure L))
    (h : @IsScalarTower K L (SeparableClosure L) A.toSMul (Algebra.toSMul : SMul L _) B.toSMul)
    (x : Brauer.Group K) : Brauer.Group L := by
  letI := B
  letI := h
  exact Brauer.restrictionWith (IsSepClosed.lift : SeparableClosure K →ₐ[K] SeparableClosure L) x

theorem restriction_composite (ι : K →+* L) (x : Brauer.Group K) :
    letI : Algebra K L := ι.toAlgebra
    Brauer.restriction ι x =
      Brauer.restrictionWith (IsSepClosed.lift : SeparableClosure K →ₐ[K] SeparableClosure L) x := by
  let A : Algebra K L := ι.toAlgebra
  let B : Algebra K (SeparableClosure L) := ((algebraMap L (SeparableClosure L)).comp ι).toAlgebra
  let C := closureAlgebra K L
  have eq : B = C := Algebra.algebra_ext B C fun t =>
    (IsScalarTower.algebraMap_apply K L (SeparableClosure L) t).symm
  have same (b c : Algebra K (SeparableClosure L)) (e : b = c) (hb hc) :
      restrictUsing b hb x = restrictUsing c hc x := by
    subst c
    rfl
  have hb : @IsScalarTower K L (SeparableClosure L) A.toSMul (Algebra.toSMul : SMul L _) B.toSMul := by
    letI := B
    exact IsScalarTower.of_algebraMap_eq' (R:=K) (S:=L) (A:=SeparableClosure L) rfl
  exact same B C eq hb (closureTower K L)

end
end Fpt.BrauerReciprocity
