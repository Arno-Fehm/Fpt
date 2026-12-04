import Fpt.Section03.General.EllipticGalois
import Mathlib.FieldTheory.Galois.GaloisClosure

/-! A single finite Galois extension contains every specified point in
a finite family of elliptic curves. Its point action agrees with restriction. -/
namespace Fpt.EllipticGalois
noncomputable section
open WeierstrassCurve.Affine
attribute [local instance] Classical.decEq

variable {K S : Type*} [Field K] [Field S] [Algebra K S] [IsGalois K S]

abbrev extendFinitePoint (W : WeierstrassCurve K) (M : FiniteGaloisIntermediateField K S) :
    Points W M →+ Points W S := Point.map (W':=W.toAffine) M.toIntermediateField.val

omit [IsGalois K S] in
theorem extendFinitePoint_injective (W : WeierstrassCurve K) (M : FiniteGaloisIntermediateField K S) :
    Function.Injective (extendFinitePoint W M) := Point.map_injective _

omit [IsGalois K S] in
theorem extendFinitePoint_smul (W : WeierstrassCurve K) (M : FiniteGaloisIntermediateField K S)
    (g : S ≃ₐ[K] S) (q : Points W M) :
    extendFinitePoint W M (g.restrictNormal M • q)=g • extendFinitePoint W M q := by
  cases q with
  | zero => rfl
  | some x y h =>
    change Point.some _ _ _=Point.some _ _ _
    rw [Point.some.injEq]
    exact ⟨g.restrictNormal_commutes M x,g.restrictNormal_commutes M y⟩

theorem finite_point_field {ι : Type*} [Finite ι] (W : ι → WeierstrassCurve K)
    (q : ∀ i, Points (W i) S) :
    ∃ M : FiniteGaloisIntermediateField K S, ∀ i, ∃ z : Points (W i) M, extendFinitePoint _ M z=q i := by
  let coord (i : ι) (j : Fin 2) : S := match q i with
    | .zero => 0
    | .some x y _ => ![x,y] j
  let X := Set.range (fun t : ι × Fin 2 => coord t.1 t.2)
  let M := FiniteGaloisIntermediateField.adjoin K X
  have mem (i : ι) (j : Fin 2) : coord i j ∈ M.toIntermediateField :=
    FiniteGaloisIntermediateField.subset_adjoin K X (Set.mem_range_self (i,j))
  refine ⟨M,fun i => ?_⟩
  cases hq : q i with
  | zero => exact ⟨0,map_zero _⟩
  | some x y h =>
    let X' : M := ⟨x,by simpa [coord,hq] using mem i 0⟩
    let Y' : M := ⟨y,by simpa [coord,hq] using mem i 1⟩
    have h' := ((W i).toAffine.baseChange_nonsingular M.toIntermediateField.val.injective X' Y').mp h
    exact ⟨.some _ _ h',rfl⟩

end
end Fpt.EllipticGalois
