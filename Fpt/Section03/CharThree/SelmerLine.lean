import Fpt.Section03.CharThree.ArithmeticCohomology
import Fpt.Section03.General.AlternatingObstruction
import Mathlib.GroupTheory.Torsion

/-! A Selmer line for the actual characteristic-three elliptic curve.
Its finite two-primary obstruction vanishes under the alternating,
nondegenerate pairing. Infinitude of rational points uses only absence of
rational two-torsion, and does not require a finite-generation hypothesis. -/
namespace Fpt.Kummer
noncomputable section

/-- Two-torsion in S is the same group whether formed in the ambient group
or inside the two-primary component of S. -/
def twoPrimaryTorsionEquiv {H : Type*} [AddCommGroup H] (S : AddSubgroup H) :
    (S ⊓ torsionTwo H : AddSubgroup H) ≃+ torsionTwo (AddCommGroup.primaryComponent S 2) where
  toFun x :=
    let s : S := ⟨x.val,x.property.1⟩
    have hs : (2:ℕ) • s=0 := Subtype.ext x.property.2
    let p : AddCommGroup.primaryComponent S 2 := ⟨s,⟨1,by simpa using hs⟩⟩
    ⟨p,Subtype.ext hs⟩
  invFun x :=
    ⟨x.val.val.val,x.val.val.property,congrArg (fun y : AddCommGroup.primaryComponent S 2 => y.val.val) x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- Group-theoretic form of the rational-point consequence of a Selmer line.
Only the two-primary part of the locally trivial group must be finite. -/
theorem infinite_of_selmer_line {M T H D : Type*} [AddCommGroup M] [AddCommGroup T]
    [AddCommGroup H] [AddCommGroup D] (S : AddSubgroup H) [Finite (AddCommGroup.primaryComponent S 2)]
    (seq : ∃ δ : modTwo M →+ T, ∃ obs : T →+ (S ⊓ torsionTwo H : AddSubgroup H),
      Function.Injective δ ∧ δ.range=obs.ker ∧ Function.Surjective obs)
    (size : Nat.card T=2) (noTwo : ∀ x : M, (2:ℕ) • x=0 → x=0)
    (B : AddCommGroup.primaryComponent S 2 →+ AddCommGroup.primaryComponent S 2 →+ D)
    (alt : ∀ x, B x x=0) (nd : ∀ x, (∀ y, B x y=0) → x=0) :
    Subsingleton (AddCommGroup.primaryComponent S 2) ∧ Infinite M := by
  obtain ⟨δ,obs,inj,ex,surj⟩ := seq
  let e := twoPrimaryTorsionEquiv S
  have primary (x : AddCommGroup.primaryComponent S 2) : ∃ n : ℕ, (2^n:ℕ) • x=0 := by
    obtain ⟨n,hn⟩ := x.property
    exact ⟨n,Subtype.ext hn⟩
  have tr := Selmer.line_obstruction (e.toAddMonoidHom.comp obs) (e.surjective.comp surj)
    size primary B alt nd
  have ss : Subsingleton (S ⊓ torsionTwo H : AddSubgroup H) := e.injective.subsingleton
  have onto : Function.Surjective δ := by
    intro y
    change y ∈ δ.range
    rw [ex]
    exact ss.elim _ _
  have hc : Nat.card (modTwo M)=2 := (Nat.card_congr (Equiv.ofBijective δ ⟨inj,onto⟩)).trans size
  refine ⟨tr,?_⟩
  by_contra! hf
  let := hf
  have : Subsingleton (torsionTwo M) := ⟨fun x y =>
    Subtype.ext ((noTwo x.val x.property).trans (noTwo y.val y.property).symm)⟩
  have h₁ : Nat.card (modTwo M)=1 := (Selmer.card_modTwo M).trans (Nat.card_unique (α:=torsionTwo M))
  omega

end
end Fpt.Kummer

namespace Fpt.CharThree
open Fpt.Kummer Fpt.EllipticGalois
noncomputable section
attribute [local instance] Classical.decEq

variable {k : Type} [Field k] [CharP k 3]

/-- Locally trivial classes of two-power order for the actual elliptic curve. -/
abbrev primarySha (a b : RatFunc k) := AddCommGroup.primaryComponent (shaGroup a b) 2

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1600000 in
/-- Once surgery has made the two-Selmer group a line, a nondegenerate
alternating pairing on the finite two-primary Sha kills every obstruction
and supplies infinitely many rational points. -/
theorem elliptic_selmer_line (a b : RatFunc k) (ha : a≠0)
    [Finite (primarySha a b)] {D : Type*} [AddCommGroup D]
    (B : primarySha a b →+ primarySha a b →+ D)
    (alt : ∀ x, B x x=0) (nd : ∀ x, (∀ y, B x y=0) → x=0)
    (size : Nat.card (selmerGroup a b ha)=2)
    (noTwo : ∀ x : Points (shortModel a b) (RatFunc k), (2:ℕ) • x=0 → x=0) :
    Subsingleton (primarySha a b) ∧ Infinite (Points (shortModel a b) (RatFunc k)) := by
  exact infinite_of_selmer_line (M:=Points (shortModel a b) (RatFunc k)) (T:=selmerGroup a b ha)
    (shaGroup a b) (elliptic_descent_exact a b ha) size noTwo B alt nd

end
end Fpt.CharThree
