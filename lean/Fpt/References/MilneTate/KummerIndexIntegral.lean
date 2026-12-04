import Fpt.References.MilneTate.KummerIndexFinite
import Fpt.References.MilneTate.KummerIndexNear
import Fpt.References.MilneTate.KummerIndexGroup

/-! The finite-index formal subgroup for an arbitrary integral elliptic
model over a local field of characteristic three. -/
namespace Fpt.MilneTate
noncomputable section
open WeierstrassCurve WeierstrassCurve.Affine Fpt.MilneGoodReduction Fpt.EllipticGalois
open IsLocalRing
attribute [local instance] Classical.decEq

/-- Every point of the formal neighborhood has a unique half in that
neighborhood, for ordinary and supersingular curves alike. -/
theorem formal_doubling {K : Type} [Field K] [CharP K 3] {Γ : Type*}
    [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ) [IsDiscreteValuationRing v.integer]
    [HenselianRing v.integer (maximalIdeal v.integer)] (E : WeierstrassCurve K)
    [E.IsElliptic] [E.IsIntegral v.integer] :
    Function.Bijective (nsmulAddMonoidHom (α:=formalNeighborhood v E) 2) := by
  let U := formalNeighborhood v E
  have noTwo (P : E.toAffine.Point) (hp : P ∈ U) (h2 : (2:ℕ) • P = 0) : P = 0 := by
    cases P with
    | zero => rfl
    | some x y h =>
      have hx := (near_some v h).mp hp
      rw [two_nsmul] at h2
      exact (hx.not_ge (twoTorsion_x_integral v E h h2)).elim
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x h
    exact Subtype.ext (noTwo _ x.property (congrArg (fun y : U => y.val) h))
  · rintro ⟨(_ | ⟨x,y,h⟩),hp⟩
    · exact ⟨0,by apply Subtype.ext; simp; rfl⟩
    · have hnx := (near_some v h).mp hp
      obtain ⟨u,hu,he⟩ := henselian_half_abscissa v E hnx
      have notTwo : (2:ℕ) • (.some x y h : E.toAffine.Point) ≠ 0 :=
        fun eq => Point.some_ne_zero _ (noTwo _ hp eq)
      obtain ⟨w,hQ,h2⟩ := rational_half_of_abscissa E h notTwo he
      exact ⟨⟨.some u w hQ,(near_some v hQ).mpr (hu ▸ hnx)⟩,Subtype.ext h2⟩

/-- A compact integral model with finite residue field has local Kummer
index equal to the order of its rational two-torsion. -/
theorem integral_finiteTwoIndex {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
    [ProperSpace K] [CharP K 3] (E : WeierstrassCurve K) [E.IsElliptic]
    [IsDiscreteValuationRing (NormedField.valuation (K:=K)).integer]
    [HenselianRing (NormedField.valuation (K:=K)).integer
      (maximalIdeal (NormedField.valuation (K:=K)).integer)]
    [E.IsIntegral (NormedField.valuation (K:=K)).integer] : HasFiniteTwoIndex E.toAffine.Point :=
  ⟨_,finite_formal_quotient E,formal_doubling _ E⟩

end
end Fpt.MilneTate
