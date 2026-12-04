import Fpt.Section03.CharThree.LocalCubicCoordinates

/-! Rational two-torsion at a cyclic Frobenius place. The active
transposition fixes two points, and the companion three-cycle fixes
only the identity. -/
namespace Fpt.CharThree
noncomputable section
open Fpt.EllipticGalois Fpt.Kummer Fpt.CompletedPlace Fpt.JointImage.ThreePointAction
attribute [local instance] Classical.decEq
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 110000

private theorem fixed_powers {G V : Type*} [Group G] [MulAction G V]
    {g : G} {v : V} (h : g • v=v) (n : ℕ) : g^n • v=v := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,mul_smul,h,ih]

private theorem kernel_card_eq_quotient {V : Type*} [AddCommGroup V] [Finite V] (f : V →+ V) :
    Nat.card f.ker=Nat.card (V ⧸ f.range) := by
  symm
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α:=f.range))
  rw [←AddSubgroup.index_eq_card,AddSubgroup.index_mul_card,AddSubgroup.card_ker_mul_card_range]

variable {F L : Type} [Field F] [Field L] [CharP F 3] [CharP L 3] {a t : F}
local notation "T" => SeparableClosure L
local notation "E" => shortModel (t^2*a) (t^3*a)
local notation "U" => GeometricTwoTorsion a t (Polynomial.SplittingField (cubicResolvent a))

private theorem rational_card_of_cyclic (j : F →+* L) (ha : a≠0) (ht : t≠0) (u : Gal(T/L))
    (cyc : ∀w : Gal(T/L), ∃ n : ℕ,
       cubicRestriction a ha (fieldRestriction j w)=(cubicRestriction a ha (fieldRestriction j u))^n) :
    Nat.card (torsionTwo (Points (WeierstrassCurve.map E j) L)) =
      Nat.card (difference (V:=U) (cubicRestriction a ha (fieldRestriction j u))).ker := by
  let W := WeierstrassCurve.map E j
  let e := localCubicEquiv j ha ht
  let ρ := (cubicRestriction a ha).comp (fieldRestriction j).toMonoidHom
  have eqv (g : Gal(T/L)) (y : U) : e (ρ g • y)=g • e y := localCubicEquiv_equivariant j ha ht g y
  have fixed (g : Gal(T/L)) (y : U) : ρ g • y=y ↔ g • e y=e y := by
    rw [←eqv,e.apply_eq_iff_eq]
  let R := rationalTorsionEquivOfGenerator W u (fun v hv σ => by
    obtain ⟨y,rfl⟩ := e.surjective v
    apply (fixed σ y).mp
    obtain ⟨n,hn : ρ σ=(ρ u)^n⟩ := cyc σ
    rw [hn]
    exact fixed_powers ((fixed u y).mpr hv) n)
  let E' : (difference (V:=U) (ρ u)).ker ≃ (difference (V:=torsionTwo (Points W T)) u).ker :=
    e.toEquiv.subtypeEquiv (fun y => by
      change (ρ u • y-y=0) ↔ u • e y-e y=0
      simp only [sub_eq_zero,fixed])
  exact (Nat.card_congr R).trans (Nat.card_congr E').symm

theorem rational_two_of_cyclic (j : F →+* L) (ha : a≠0) (ht : t≠0) (u : Gal(T/L))
    (cyc : ∀w : Gal(T/L), ∃ n : ℕ,
       cubicRestriction a ha (fieldRestriction j w)=(cubicRestriction a ha (fieldRestriction j u))^n)
    (h : Nat.card (U ⧸ (difference (V:=U) (cubicRestriction a ha (fieldRestriction j u))).range)=2) :
    Nat.card (GeometricTwoTorsion (j a) (j t) L)=2 := by
  let := Nat.finite_of_card_ne_zero (α:=U) (by
    rw [Nat.card_congr (cubicTorsionEquiv ha ht).toEquiv,abs_two_card ha ht]
    decide)
  have rat := rational_card_of_cyclic j ha ht u cyc
  rw [shortTwist_map] at rat
  exact rat.trans ((kernel_card_eq_quotient _).trans h)

theorem rational_one_of_cyclic (j : F →+* L) (ha : a≠0) (ht : t≠0) (u : Gal(T/L))
    (cyc : ∀w : Gal(T/L), ∃ n : ℕ,
       cubicRestriction a ha (fieldRestriction j w)=(cubicRestriction a ha (fieldRestriction j u))^n)
    (h : ∀ x : U, cubicRestriction a ha (fieldRestriction j u) • x=x → x=0) :
    Nat.card (GeometricTwoTorsion (j a) (j t) L)=1 := by
  let d := difference (V:=U) (cubicRestriction a ha (fieldRestriction j u))
  let : Subsingleton d.ker := ⟨fun x y => Subtype.ext
    ((h x.val (sub_eq_zero.mp x.property)).trans (h y.val (sub_eq_zero.mp y.property)).symm)⟩
  have rat := rational_card_of_cyclic j ha ht u cyc
  rw [shortTwist_map] at rat
  exact rat.trans (Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,inferInstance⟩)

end
end Fpt.CharThree
