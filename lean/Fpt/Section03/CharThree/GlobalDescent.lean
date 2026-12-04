import Fpt.Section03.CharThree.ConstantDescent
import Fpt.Section03.CharThree.QuarticKummer
import Fpt.Section03.CharThree.TwoTorsion

/-! From the global Selmer line to affine points of the original quartic.
The hypotheses concern the actual Selmer and Tate–Shafarevich groups. -/
namespace Fpt.CharThree
noncomputable section
open Polynomial Fpt.Kummer Fpt.EllipticGalois Fpt.CompletedPlace
attribute [local instance] Classical.decEq
variable {k : Type} [Field k] [CharP k 3]
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 1800000

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1200000 in
/-- A Selmer class has zero global obstruction if the two-primary Sha is zero. -/
theorem forget_eq_zero_of_trivial_primary (a b : RatFunc k) (ha : a≠0)
    (tr : Subsingleton (primarySha a b))
    {z : HOneTwo (geometricCoboundary (shortModel a b))} (hz : z∈selmerGroup a b ha) :
    forget (geometricCoboundary (shortModel a b)) z=0 := by
  let V := geometricCoboundary (shortModel a b)
  have hl : forget V z ∈ shaGroup a b := by
    apply AddSubgroup.mem_iInf.mpr
    exact (mem_selmerGroup_iff_locally_trivial a b ha z).mp hz
  have h2 : (2:ℕ) • forget V z=0 := by
    have hm : forget V z ∈ (forget V).range := ⟨z,rfl⟩
    rw [forget_range V (geometric_doubling a b ha)] at hm
    exact hm
  let x : shaGroup a b := ⟨forget V z,hl⟩
  let p : primarySha a b := ⟨x,⟨1,by simpa only [pow_one] using (Subtype.ext h2 : (2:ℕ) • x=0)⟩⟩
  exact congrArg (fun u : primarySha a b => u.val.val) (tr.elim p 0)

/-- The two conditions the twist surgery must arrange on a single curve. -/
structure MarkedSelmerLine (a t : RatFunc k) : Prop where
  smooth : a≠0
  twist_ne_zero : t≠0
  card : Nat.card (selmerGroup (t^2*a) (t^3*a) (mul_ne_zero (pow_ne_zero _ twist_ne_zero) smooth))=2
  marked : absoluteBranchClass smooth twist_ne_zero ∈
    selmerGroup (t^2*a) (t^3*a) (mul_ne_zero (pow_ne_zero _ twist_ne_zero) smooth)

private abbrev PrimaryShaGroup (a b : RatFunc k) : Type := ↥(primarySha a b)

abbrev TwistPrimarySha (a t : RatFunc k) : Type := PrimaryShaGroup (t^2*a) (t^3*a)

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1600000 in
/-- A marked Selmer line with finite, perfectly alternating two-primary Sha
produces a rational point off both coordinate axes of the quartic. -/
theorem MarkedSelmerLine.affinePoint {a t : RatFunc k} (line : MarkedSelmerLine a t)
    [Finite (TwistPrimarySha a t)] {D : Type*} [AddCommGroup D]
    (B : TwistPrimarySha a t →+ TwistPrimarySha a t →+ D)
    (alt : ∀ x, B x x=0) (nd : ∀ x, (∀ y, B x y=0) → x=0)
    (noTwo : ∀ x : Geometric a t (RatFunc k), (2:ℕ) • x=0 → x=0) :
    ∃ x y : RatFunc k, x≠0 ∧ y≠0 ∧ y^2=t*(a*x^4+x+1) := by
  have ha := mul_ne_zero (pow_ne_zero 2 line.twist_ne_zero) line.smooth
  obtain ⟨tr,inf⟩ := elliptic_selmer_line _ _ ha B alt nd line.card noTwo
  let := inf
  apply (absoluteBranchClass_mem_kummer_iff line.smooth line.twist_ne_zero).mp
  rw [delta_range]
  exact forget_eq_zero_of_trivial_primary _ _ ha tr line.marked

/-- Simplicity at a sign prime excludes rational two-torsion, in exactly
the group of rational points used in descent, for every nonzero twist. -/
theorem no_geometric_two_of_sign {P a : k[X]} (hp : Irreducible P) (hd : P∣a) (hs : ¬P^2∣a)
    {t : RatFunc k} (ht : t≠0) :
    ∀ x : Geometric (algebraMap k[X] (RatFunc k) a) t (RatFunc k), (2:ℕ) • x=0 → x=0 := by
  let A := algebraMap k[X] (RatFunc k) a
  let e : (TwistCurve A t).Point ≃+ Geometric A t (RatFunc k) := toGeometric A t
  intro x hx
  by_contra hn
  have hy : e.symm x ≠ 0 := fun h => hn (e.symm.injective (h.trans e.symm.map_zero.symm))
  have hh : e.symm x + e.symm x=0 := by rw [←two_nsmul,←map_nsmul,hx,map_zero]
  exact (no_twisted_two_torsion hp hd hs ht).false ⟨e.symm x,hy,hh⟩

/-- Finiteness and the nondegenerate alternating Cassels–Tate pairing
on the actual two-primary Tate–Shafarevich group of the twist. -/
def FiniteAlternatingSha (a t : RatFunc k) : Prop :=
  Finite (TwistPrimarySha a t) ∧
    ∃ B : TwistPrimarySha a t →+ TwistPrimarySha a t →+ ℚ ⧸ AddSubgroup.zmultiples (1:ℚ),
      (∀ x, B x x=0) ∧ ∀ x, (∀ y, B x y=0) → x=0

/-- At a simple sign prime no additional condition on rational torsion
is needed to obtain the two nonzero quartic coordinates. -/
theorem MarkedSelmerLine.affinePoint_of_simple_sign {P a : k[X]} (hp : Irreducible P)
    (hd : P∣a) (hs : ¬P^2∣a) {t : RatFunc k}
    (line : MarkedSelmerLine (algebraMap k[X] (RatFunc k) a) t)
    (pairing : FiniteAlternatingSha (algebraMap k[X] (RatFunc k) a) t) :
    ∃ x y : RatFunc k, x≠0 ∧ y≠0 ∧ y^2=t*(algebraMap k[X] (RatFunc k) a*x^4+x+1) := by
  obtain ⟨hf,B,alt,nd⟩ := pairing
  let := hf
  exact line.affinePoint B alt nd (no_geometric_two_of_sign hp hd hs line.twist_ne_zero)

end
end Fpt.CharThree
