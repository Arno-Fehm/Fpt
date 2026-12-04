import Fpt.References.BrauerReciprocity.GeometricCochain
import Fpt.References.MilneTate.LocalHilbertStageColimit

/-! A vanishing theorem for finite relative unit cohomology over an
algebraic subfield supplies a finite coboundary on the subgroup fixing it. -/
namespace Fpt.BrauerReciprocity
open Fpt.MilneTate.BrauerStage Fpt.PoonenStoll IntermediateField
noncomputable section
variable {K : Type} [Field K]
local notation "S" => SeparableClosure K

private theorem exists_relative_field (A : IntermediateField K S) (E : Stage K) :
    ∃ M : FiniteGaloisIntermediateField A S, E.toIntermediateField ≤ M.toIntermediateField.restrictScalars K := by
  let : IsGalois A S := IsGalois.tower_top_of_isGalois K A S
  obtain ⟨T,hT⟩ := (IntermediateField.essFiniteType_iff.mp
    (inferInstance : Algebra.EssFiniteType K E) : E.toIntermediateField.FG)
  refine ⟨FiniteGaloisIntermediateField.adjoin A (T : Set S),?_⟩
  rw [← hT]
  exact adjoin_le_iff.mpr (FiniteGaloisIntermediateField.subset_adjoin A _)

variable (A : IntermediateField K (SeparableClosure K)) (E : Stage K)
variable (M : FiniteGaloisIntermediateField A (SeparableClosure K))
  [Algebra E M] [IsScalarTower K E M] [IsScalarTower E M (SeparableClosure K)]

private def down : Gal(M/A) →* Gal(E/K) :=
  (AlgEquiv.restrictNormalHom (F:=K) (K₁:=M) E).comp (AlgEquiv.restrictScalarsHom K)

private def includeUnits : Coeff E →+ RelativeCoeff A M :=
  (Units.map (algebraMap E M).toMonoidHom).toAdditive

omit [IsScalarTower E M (SeparableClosure K)] in
private theorem includeUnits_action (σ : Gal(M/A)) (u : Coeff E) :
    includeUnits A E M ((Rep.ofAlgebraAutOnUnits K E).ρ (down A E M σ) u) =
      (Rep.ofAlgebraAutOnUnits A M).ρ σ (includeUnits A E M u) :=
  congrArg Additive.ofMul (Units.ext ((σ.restrictScalars K).restrictNormal_commutes E u.toMul.val))

private def relativeCocycle (z : finiteCocycles E) : groupCohomology.cocycles₂ (Rep.ofAlgebraAutOnUnits A M) := by
  let r := down A E M
  exact ⟨fun p => includeUnits A E M (z.val (r p.1,r p.2)), by
    apply (groupCohomology.mem_cocycles₂_iff _).mpr
    intro g h j
    have eq := congrArg (includeUnits A E M) ((groupCohomology.mem_cocycles₂_iff z.val).mp z.property (r g) (r h) (r j))
    simpa only [r,map_add,includeUnits_action,map_mul] using eq⟩

private theorem down_relative (g : A.fixingSubgroup) : down A E M (relativeRes A M g) = res E g.val := by
  apply AlgEquiv.ext
  intro y
  apply E.val.injective
  have eq := congrArg (fun m : M => (m : S)) (((relativeRes A M g).restrictScalars K).restrictNormal_commutes E y)
  change algebraMap M S (algebraMap E M ((down A E M (relativeRes A M g)) y)) =
    ((relativeRes A M g) (algebraMap E M y) : S) at eq
  rw [← IsScalarTower.algebraMap_apply] at eq
  exact eq.trans ((relativeRes_apply A M g (algebraMap E M y)).trans
    ((congrArg g.val (IsScalarTower.algebraMap_apply E M S y).symm).trans (g.val.restrictNormal_commutes E y).symm))

private theorem value_relativeCocycle (z : finiteCocycles E) (g h : A.fixingSubgroup) :
    relativeEmbed A M ((relativeCocycle A E M z).val (relativeRes A M g,relativeRes A M h)) =
      (inflate E z).val (g.val,h.val) := by
  change relativeEmbed A M (includeUnits A E M (z.val
    (down A E M (relativeRes A M g),down A E M (relativeRes A M h)))) = _
  rw [down_relative,down_relative]
  apply Units.ext
  exact (IsScalarTower.algebraMap_apply E M S _).symm

private theorem value_relativeBoundary (u : Gal(M/A) → RelativeCoeff A M) (g h : A.fixingSubgroup) :
    relativeEmbed A M (groupCohomology.d₁₂ (Rep.ofAlgebraAutOnUnits A M) u (relativeRes A M g,relativeRes A M h)) =
      g.val • relativeEmbed A M (u (relativeRes A M h)) -
        relativeEmbed A M (u (relativeRes A M (g*h))) + relativeEmbed A M (u (relativeRes A M g)) := by
  change relativeEmbed A M ((Rep.ofAlgebraAutOnUnits A M).ρ (relativeRes A M g) (u (relativeRes A M h)) -
    u (relativeRes A M g * relativeRes A M h) + u (relativeRes A M g)) = _
  rw [(relativeEmbed A M).map_add,(relativeEmbed A M).map_sub,relativeEmbed_action,
    (relativeRes A M).map_mul]

private theorem relativePrimitive (z : finiteCocycles E)
    (zero : ∀ c : groupCohomology.H2 (Rep.ofAlgebraAutOnUnits A M), c = 0) :
    ∃ u : Gal(M/A) → RelativeCoeff A M, ∀ g h : A.fixingSubgroup,
      (inflate E z).val (g.val,h.val) =
        g.val • relativeEmbed A M (u (relativeRes A M h)) -
          relativeEmbed A M (u (relativeRes A M (g*h))) + relativeEmbed A M (u (relativeRes A M g)) := by
  let t := relativeCocycle A E M z
  obtain ⟨u,hu⟩ := (groupCohomology.H2π_eq_zero_iff t).mp (zero _)
  refine ⟨u,fun g h => ?_⟩
  have eq := congrArg (fun w : Gal(M/A) × Gal(M/A) → RelativeCoeff A M =>
    relativeEmbed A M (w (relativeRes A M g,relativeRes A M h))) hu
  exact (value_relativeCocycle A E M z g h).symm.trans
    (eq.symm.trans (value_relativeBoundary A M u g h))

set_option maxHeartbeats 1300000 in
theorem finite_boundary_over_subfield (z : finiteCocycles E)
    (zero : ∀ (T : FiniteGaloisIntermediateField A S)
      (c : groupCohomology.H2 (Rep.ofAlgebraAutOnUnits A T)), c = 0) :
    ∃ (J : Stage K) (_ : E ≤ J) (w : finiteCocycles J),
      inflation J (project J w) = inflation E (project E z) ∧
      ∀ g ∈ A.fixingSubgroup, ∀ h ∈ A.fixingSubgroup, (inflate J w).val (g,h) = 0 := by
  obtain ⟨T,ht⟩ := exists_relative_field A E
  let : Algebra E T := (IntermediateField.inclusion ht).toAlgebra
  let : IsScalarTower K E T := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower E T S := IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨u,hu⟩ := relativePrimitive A E T z (zero T)
  obtain ⟨J,hE,f,hf⟩ := cochain_on_base_stage A T E u
  let zJ := (transition hE).onCocycles z
  let w := zJ - finiteBoundary J f
  refine ⟨J,hE,w,?_,?_⟩
  · have eq : project J w = project J zJ :=
      ((project J).map_sub zJ (finiteBoundary J f)).trans (by rw [project_finiteBoundary,sub_zero])
    exact (congrArg (inflation J) (eq.trans ((transition hE).project_natural z).symm)).trans
      (inflation_transition hE _)
  · intro g hg h hh
    let a : A.fixingSubgroup := ⟨g,hg⟩
    let b : A.fixingSubgroup := ⟨h,hh⟩
    have moved := congrArg (fun c => c.val (g,h)) ((transition hE).inflate_natural z)
    change (inflate J zJ).val (g,h) = _ at moved
    change (inflate J w).val (g,h) = 0
    rw [show inflate J w = inflate J zJ - inflate J (finiteBoundary J f) from map_sub _ _ _]
    change (inflate J zJ).val (g,h) - (inflate J (finiteBoundary J f)).val (g,h) = 0
    apply sub_eq_zero.mpr
    rw [moved,hu a b]
    change _ = embed J ((Rep.ofAlgebraAutOnUnits K J).ρ (res J g) (f (res J h)) -
      f (res J g * res J h) + f (res J g))
    rw [map_add (embed J),map_sub (embed J),embed_action,← map_mul (res J)]
    exact congrArg₂ (· + ·) (congrArg₂ (· - ·) (congrArg (g • ·) (hf b).symm) (hf (a*b)).symm) (hf a).symm

end
end Fpt.BrauerReciprocity
