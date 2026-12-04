import Mathlib.AlgebraicGeometry.Pullbacks

/-! Pulling the components of a scalar double overlap back to a scheme. -/

namespace Fpt.MilneConstant

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u
noncomputable section

variable {Y S B : Scheme.{u}} (a : Y ⟶ B) (b : S ⟶ B)

local notation "p" => pullback.fst a b
local notation "q" => pullback.snd a b
local notation "D" => pullback p p
local notation "G" => pullback b b

/-- The double overlap on a base-changed scheme maps to the double overlap
on the scalar schemes by taking the two scalar coordinates. -/
def baseChangeOverlapToScalars : D ⟶ G :=
  pullback.lift (pullback.fst p p ≫ q) (pullback.snd p p ≫ q) (by
    simp only [Category.assoc, ← pullback.condition (f := a) (g := b),
      pullback.condition_assoc (f := p) (g := p)])

/-- The component inclusion specified by a map over the ground scheme. -/
def baseChangeOverlapGraph (g : pullback a b ⟶ pullback a b) (h : g ≫ p = p) :
    pullback a b ⟶ D :=
  pullback.lift (𝟙 _) g (by simpa using h.symm)

/-- The graph of a semilinear map is the pullback of its scalar component
along the scalar-coordinate map of the double overlap. -/
theorem isPullback_baseChangeOverlapGraph (j : S ⟶ G)
    (hj : j ≫ pullback.fst b b = 𝟙 _)
    (g : pullback a b ⟶ pullback a b) (hp : g ≫ p = p)
    (hq : g ≫ q = q ≫ j ≫ pullback.snd b b) :
    IsPullback q (baseChangeOverlapGraph a b g hp) j (baseChangeOverlapToScalars a b) := by
  have square : CommSq q (baseChangeOverlapGraph a b g hp) j (baseChangeOverlapToScalars a b) :=
    ⟨by apply pullback.hom_ext <;> simp [baseChangeOverlapGraph, baseChangeOverlapToScalars, hj, hq]⟩
  apply IsPullback.of_isLimit' square
  refine PullbackCone.IsLimit.mk _ (fun t => t.snd ≫ pullback.fst p p) ?_ ?_ ?_
  · intro t
    have h := congrArg (fun m => m ≫ pullback.fst b b) t.condition
    simpa [baseChangeOverlapToScalars, Category.assoc, hj] using h.symm
  · intro t
    apply pullback.hom_ext
    · simp [baseChangeOverlapGraph, Category.assoc]
    · simp only [baseChangeOverlapGraph, Category.assoc, pullback.lift_snd]
      apply pullback.hom_ext
      · simp only [Category.assoc, hp, pullback.condition]
      · rw [Category.assoc, Category.assoc, hq]
        have h₁ := congrArg (fun m => m ≫ pullback.fst b b) t.condition
        have h₂ := congrArg (fun m => m ≫ pullback.snd b b) t.condition
        simp only [baseChangeOverlapToScalars, Category.assoc, pullback.lift_fst, hj,
          Category.comp_id] at h₁
        simp only [baseChangeOverlapToScalars, Category.assoc, pullback.lift_snd] at h₂
        calc
          _ = t.fst ≫ j ≫ pullback.snd b b :=
            congrArg (· ≫ j ≫ pullback.snd b b) ((Category.assoc _ _ _).trans h₁.symm)
          _ = _ := h₂.trans (Category.assoc _ _ _).symm
  · intro t m hm₁ hm₂
    have h := congrArg (fun n => n ≫ pullback.fst p p) hm₂
    simpa [baseChangeOverlapGraph, Category.assoc] using h

end
end Fpt.MilneConstant
