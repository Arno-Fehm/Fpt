import Fpt.Section03.General.FiniteRestriction
import Mathlib.GroupTheory.Torsion

/-! Descent of two-primary finiteness. Once the two-torsion is finite, a
finite restriction image suffices, even without finite generation of the
rational point group upstairs. -/
namespace Fpt.Kummer
noncomputable section

private theorem finite_pow_two_kernel (S : Type*) [AddCommGroup S] [Finite (torsionTwo S)] (n : ℕ) :
    Finite (nsmulAddMonoidHom (α:=S) (2^n)).ker := by
  induction n with
  | zero =>
    have : Subsingleton (nsmulAddMonoidHom (α:=S) (2^0)).ker := ⟨fun x y => Subtype.ext (by
      have hx : (2^0:ℕ) • x.val=0 := x.property
      have hy : (2^0:ℕ) • y.val=0 := y.property
      simpa using hx.trans hy.symm)⟩
    infer_instance
  | succ n ih =>
    let A := (nsmulAddMonoidHom (α:=S) (2^(n+1))).ker
    let B := (nsmulAddMonoidHom (α:=S) (2^n)).ker
    let f : A →+ B := ((nsmulAddMonoidHom (α:=S) 2).comp A.subtype).codRestrict B (fun x => by
      change (2^n:ℕ) • (2 • x.val)=0
      rw [←mul_nsmul,←pow_succ']
      exact x.property)
    have : Finite f.ker := Finite.of_injective
      (fun x : f.ker => (⟨x.val.val,congrArg Subtype.val x.property⟩ : torsionTwo S))
      (fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z : torsionTwo S => z.val) h)))
    exact f.finite_iff_finite_ker_range.mpr ⟨inferInstance,inferInstance⟩

/-- Bounded exponent and finite two-torsion imply that the entire
two-primary group is finite. -/
theorem finite_primary_of_bounded {S : Type*} [AddCommGroup S] [Finite (torsionTwo S)]
    {m : ℕ} (hm : 0<m) (ann : ∀ x : S, m • x=0) :
    Finite (AddCommGroup.primaryComponent S 2) := by
  have := finite_pow_two_kernel S m
  have bound (x : AddCommGroup.primaryComponent S 2) : (2^m:ℕ) • x.val=0 := by
    obtain ⟨j,hj⟩ := x.property
    obtain ⟨n,_,hn⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hj)
    have hd : addOrderOf x.val ∣ m := addOrderOf_dvd_iff_nsmul_eq_zero.mpr (ann _)
    rw [hn] at hd
    have hp : 2^n ≤ m := Nat.le_of_dvd hm hd
    have hnm : n ≤ m := (Nat.le_of_lt (Nat.lt_pow_self (by decide : 1<2))).trans hp
    apply addOrderOf_dvd_iff_nsmul_eq_zero.mp
    rw [hn]
    exact pow_dvd_pow 2 hnm
  exact Finite.of_injective (fun x : AddCommGroup.primaryComponent S 2 =>
    (⟨x.val,bound x⟩ : (nsmulAddMonoidHom (α:=S) (2^m)).ker))
    (fun _ _ h => Subtype.ext (congrArg (fun z : (nsmulAddMonoidHom (α:=S) (2^m)).ker => z.val) h))

variable {G A : Type*} [Group G] [TopologicalSpace G] [AddCommGroup A]
  [TopologicalSpace A] [IsTopologicalAddGroup A] [DistribMulAction G A] [ContinuousSMul G A]

/-- An index annihilates the restriction kernel. A finite restriction image
therefore bounds the exponent of S, and finiteness of S[2] suffices to descend
two-primary finiteness. -/
theorem finite_primary_of_restriction (N : Subgroup G) [N.Normal] [Finite (G ⧸ N)]
    (S : AddSubgroup (continuousHOne G A)) [Finite (torsionTwo S)]
    [Finite (S.map (restrictHOne N))] : Finite (AddCommGroup.primaryComponent S 2) := by
  let T := S.map (restrictHOne N)
  let f : S →+ T := ((restrictHOne N).comp S.subtype).codRestrict T (fun x => ⟨x.val,x.property,rfl⟩)
  have hidx : 0 < N.index := by rw [Subgroup.index_eq_card]; exact Nat.card_pos
  apply finite_primary_of_bounded (Nat.mul_pos hidx (Nat.card_pos (α:=T)))
  intro x
  have hz : (Nat.card T) • f x=0 := card_nsmul_eq_zero'
  have hres : restrictHOne N ((Nat.card T) • x.val)=0 := by
    rw [map_nsmul]
    exact congrArg Subtype.val hz
  apply Subtype.ext
  change (N.index*Nat.card T) • x.val=0
  rw [Nat.mul_comm,mul_nsmul]
  exact index_nsmul_eq_zero_of_restrict N _ hres

end
end Fpt.Kummer
