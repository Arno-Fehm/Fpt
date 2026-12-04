import Fpt.References.MilneTate.KummerIndexNeighborhood
import Mathlib.Analysis.Normed.Field.Ultra

/-! Compactness gives finite index of the formal neighborhood, including
at bad reduction. Each neighborhood of an integral point is covered by
its two opposite cosets; the symmetric abscissae suffice to detect this. -/
namespace Fpt.MilneTate
noncomputable section
open WeierstrassCurve WeierstrassCurve.Affine Fpt.LocalRamification
attribute [local instance] Classical.decEq
open scoped NNReal

variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]

private def last_small (v : Valuation K Γ) (f : Fin 3 → K) :=
  v (f 2) < max (v (f 0)) (v (f 1))

private theorem last_small_smul (v : Valuation K Γ) {t : K} (ht : t ≠ 0) (f : Fin 3 → K) :
    last_small v (t • f) ↔ last_small v f := by
  simp only [last_small,Pi.smul_apply,smul_eq_mul,map_mul,lt_max_iff,
    mul_lt_mul_iff_right₀ (v.pos_iff.mpr ht)]

private theorem near_or_near (v : Valuation K Γ) {E : WeierstrassCurve K} (P Q : E.toAffine.Point)
    (h : last_small v (P.sym2x Q)) : NearInfinity v P ∨ NearInfinity v Q := by
  cases P with
  | zero => exact Or.inl (near_zero v E)
  | some x y hp =>
    cases Q with
    | zero => exact Or.inr (near_zero v E)
    | some u w hq =>
      rw [near_some,near_some]
      by_contra! hi
      rw [Affine.Point.sym2x_some_some] at h
      change v 1 < max (v (x*u)) (v (x+u)) at h
      rw [map_one,map_mul] at h
      apply h.not_ge
      exact max_le ((mul_le_mul' hi.1 hi.2).trans (one_mul _).le)
        ((v.map_add _ _).trans (max_le hi.1 hi.2))

private def triple (E : WeierstrassCurve K) (x u : K) : Fin 3 → K :=
  ![(x*u)^2-E.b₄*(x*u)-E.b₆*(x+u)-E.b₈,
    2*(x+u)*(x*u)+E.b₂*(x*u)+E.b₄*(x+u)+E.b₆,(x-u)^2]

private theorem near_add_or_sub (v : Valuation K Γ) {E : WeierstrassCurve K}
    {x y u w : K} (P : E.toAffine.Nonsingular x y) (Q : E.toAffine.Nonsingular u w)
    (small : last_small v (triple E x u)) :
    NearInfinity v (.some _ _ P + .some _ _ Q) ∨ NearInfinity v (.some _ _ P - .some _ _ Q) := by
  apply near_or_near
  obtain ⟨t,ht,he⟩ := (Affine.Point.some _ _ P).sym2x_add_sub_eq_addSubMap_sym2x (.some _ _ Q)
  apply (last_small_smul v ht _).mp
  rw [he,Affine.Point.addSubMap_sym2x_some_some]
  exact small

private theorem on_diagonal (v : Valuation K Γ) {E : WeierstrassCurve K}
    {x y : K} (P : E.toAffine.Nonsingular x y) : last_small v (triple E x x) := by
  have h := (Affine.Point.some _ _ P).sym2x_add_sub_eq_addSubMap_sym2x (.some _ _ P)
  obtain ⟨t,ht,he⟩ := h
  rw [sub_self,Affine.Point.addSubMap_sym2x_some_some] at he
  change last_small v _
  rw [show triple E x x = _ from he.symm,last_small_smul _ ht]
  cases (Affine.Point.some _ _ P + .some _ _ P) <;>
    simp [last_small,← Affine.Point.zero_def]

section LocalField
variable {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F] [ProperSpace F]
local notation "v" => (NormedField.valuation (K:=F))

/-- Every integral point has a neighborhood covered by two opposite
cosets of the formal subgroup. Finite index follows by compactness. -/
theorem finite_formal_quotient (E : WeierstrassCurve F) [E.IsElliptic]
    [IsDiscreteValuationRing (NormedField.valuation (K:=F)).integer]
    [E.IsIntegral (NormedField.valuation (K:=F)).integer] :
    Finite (E.toAffine.Point ⧸ formalNeighborhood v E) := by
  let Z : Set (F × F) := {p | E.toAffine.Equation p.1 p.2 ∧ ‖p.1‖ ≤ 1 ∧ ‖p.2‖ ≤ 1}
  have hcomp : IsCompact Z := by
    let K₀ := Metric.closedBall (0:F) 1
    have hc : IsCompact K₀ := isCompact_closedBall _ _
    have hclosed : IsClosed {p : F × F | E.toAffine.Equation p.1 p.2} := by
      simp only [Affine.equation_iff]
      exact isClosed_eq (by fun_prop) (by fun_prop)
    have heq : Z = {p : F × F | E.toAffine.Equation p.1 p.2} ∩ (K₀ ×ˢ K₀) := by
      ext p
      simp [Z,K₀,Metric.mem_closedBall]
    rw [heq]
    exact (hc.prod hc).inter_left hclosed
  let pts (p : Z) := E.toAffine.equation_iff_nonsingular.mp p.property.1
  let U (p : Z) := {z : F × F | last_small v (triple E z.1 p.val.1)}
  have op (p : Z) : IsOpen (U p) := by
    change IsOpen {z : F × F | ‖(z.1-p.val.1)^2‖₊ <
      max ‖(z.1*p.val.1)^2-E.b₄*(z.1*p.val.1)-E.b₆*(z.1+p.val.1)-E.b₈‖₊
        ‖2*(z.1+p.val.1)*(z.1*p.val.1)+E.b₂*(z.1*p.val.1)+E.b₄*(z.1+p.val.1)+E.b₆‖₊}
    exact isOpen_lt (by fun_prop) (by fun_prop)
  have cover : Z ⊆ ⋃ p : Z, U p := fun p hp => Set.mem_iUnion.mpr ⟨⟨p,hp⟩,on_diagonal v (pts ⟨p,hp⟩)⟩
  obtain ⟨s,hs⟩ := hcomp.elim_finite_subcover U op cover
  let H := formalNeighborhood v E
  let q := QuotientAddGroup.mk' H
  let pnt (p : Z) : E.toAffine.Point := .some _ _ (pts p)
  let rep (o : Option (s × Bool)) : E.toAffine.Point ⧸ H :=
    o.elim 0 (fun ⟨p,b⟩ => if b then q (pnt p.val) else -q (pnt p.val))
  apply Finite.of_surjective rep
  intro c
  obtain ⟨P,rfl⟩ := QuotientAddGroup.mk'_surjective H c
  by_cases mem : P ∈ H
  · exact ⟨none,((QuotientAddGroup.eq_zero_iff P).mpr mem).symm⟩
  cases P with
  | zero => exact (mem (near_zero v E)).elim
  | some x y hp =>
    have hx : v x ≤ 1 := le_of_not_gt (fun h => mem ((near_some v hp).mpr h))
    have hy : v y ≤ 1 := (normalized_le_one_iff v y).mp
      (WeierstrassCurve.valuation_le_one_of_equation (NormedField.valuation (K:=F)).integer E hp.1
        ((normalized_le_one_iff v x).mpr hx))
    have hz : (x,y) ∈ Z := ⟨hp.1,by exact_mod_cast hx,by exact_mod_cast hy⟩
    obtain ⟨p,hps,hpU⟩ := Set.mem_iUnion₂.mp (hs hz)
    rcases near_add_or_sub v hp (pts p) hpU with plus | minus
    · refine ⟨some (⟨p,hps⟩,false),?_⟩
      change -q (pnt p) = q (.some x y hp)
      exact neg_eq_iff_add_eq_zero.mpr (by rw [add_comm,← map_add]; exact (QuotientAddGroup.eq_zero_iff _).mpr plus)
    · refine ⟨some (⟨p,hps⟩,true),?_⟩
      exact ((QuotientAddGroup.eq_iff_sub_mem).mpr minus).symm
end LocalField

end
end Fpt.MilneTate
