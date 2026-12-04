import Fpt.References.MilneTate.CupSplitKummerRepresentatives

/-! Two halves whose doubles have the same finite abscissa give the
same two-torsion Kummer class, since the doubles are equal up to sign. -/

namespace Fpt.MilneTate.SplitKummer
open WeierstrassCurve WeierstrassCurve.Affine Fpt.Kummer Fpt.EllipticGalois
noncomputable section
attribute [local instance] Classical.decEq

private theorem class_eq_of_double {A Z : Type*} [AddCommGroup A] [AddCommGroup Z] (d : A →+ Z)
    {Q R : A} {z t : torsionTwo Z} (hz : z.val=d Q) (ht : t.val=d R) (h : 2 • Q=2 • R) :
    QuotientAddGroup.mk' (boundaryTwo d).range z = QuotientAddGroup.mk' _ t := by
  apply sub_eq_zero.mp
  rw [←map_sub]
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  refine ⟨⟨Q-R,by change 2 • (Q-R)=0; rw [nsmul_sub,h,sub_self]⟩,Subtype.ext ?_⟩
  change d (Q-R)=z.val-t.val
  rw [map_sub,hz,ht]

theorem HalfRepresentative.class_eq_of_abscissa {K : Type} [Field K] [CharP K 3]
    {E : WeierstrassCurve K} {c c' : HOneTwo (geometricCoboundary E)}
    (p : HalfRepresentative E c) (q : HalfRepresentative E c') (hx : p.X=q.X) : c=c' := by
  let d := geometricCoboundary E
  let Q : Points E (SeparableClosure K) := .some p.x p.y p.halfPoint
  let R : Points E (SeparableClosure K) := .some q.x q.y q.halfPoint
  have he := (Point.X_eq_iff (h₁:=p.doublePoint) (h₂:=q.doublePoint)).mp
    (congrArg (algebraMap K (SeparableClosure K)) hx)
  let P : Points E (SeparableClosure K) := .some _ _ p.doublePoint
  let S : Points E (SeparableClosure K) := .some _ _ q.doublePoint
  have hQ : (2 : ℕ) • Q = P := p.double_eq
  have hR : (2 : ℕ) • R = S := q.double_eq
  have cases : (2 : ℕ) • Q = (2 : ℕ) • R ∨ (2 : ℕ) • Q = (-(2 • R) : Points E (SeparableClosure K)) := by
    rcases he with h | h
    · exact Or.inl (hQ.trans (h.trans hR.symm))
    · exact Or.inr (hQ.trans (h.trans (congrArg Neg.neg hR.symm)))
  apply p.class_eq.symm.trans
  apply Eq.trans _ q.class_eq
  rcases cases with h | h
  · exact class_eq_of_double d p.coboundary q.coboundary h
  · have neg : -q.cocycle=q.cocycle := by
      apply Subtype.ext
      exact (eq_neg_of_add_eq_zero_left (by simpa only [two_nsmul] using
        (show 2 • q.cocycle.val=0 from q.cocycle.property))).symm
    have hneg : (-q.cocycle).val=d (-R) := (congrArg Neg.neg q.coboundary).trans (map_neg d R).symm
    exact (class_eq_of_double d p.coboundary hneg (h.trans (smul_neg (2:ℕ) R).symm)).trans
      (congrArg (QuotientAddGroup.mk' (boundaryTwo d).range) neg)

end
end Fpt.MilneTate.SplitKummer
