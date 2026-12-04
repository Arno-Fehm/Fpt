import Fpt.References.BrauerReciprocity.LocalNorm
import Fpt.References.BrauerReciprocity.LocalResidueBit
import Fpt.References.MilneTate.LocalHilbertComparison
import Fpt.References.MilneTate.WeilTwoSigns

/-! The tame formula for a pair of arbitrary field units, with the angular
units and the two orders exhibited explicitly. -/
namespace Fpt.BrauerReciprocity
open Fpt.CompletedPlace Fpt.MilneLocalEuler Fpt.MilneTate IsLocalRing ClassFieldTheory
noncomputable section
variable {K : Type*} [Field K] [NeZero (2:K)]

/-- The quadratic Hilbert symbol in the same two-sign target as the residue character. -/
def hilbertSign (B : HilbertPairing K 2) : Kˣ →* Kˣ →* SignGroup := by
  let e := (MulEquiv.ofBijective (signToRoots K) (signToRoots_bijective K)).symm
  let q := powerClass K 2
  exact {
    toFun := fun a => e.toMonoidHom.comp ((B (q a)).comp q)
    map_one' := MonoidHom.ext fun c => by
      change e (B (q 1) (q c)) = 1
      rw [map_one q,map_one B,MonoidHom.one_apply]
      exact e.map_one
    map_mul' := fun a b => MonoidHom.ext fun c => by
      change e (B (q (a*b)) (q c)) = e (B (q a) (q c)) * e (B (q b) (q c))
      rw [map_mul q,map_mul B,MonoidHom.mul_apply]
      exact e.map_mul _ _ }

theorem hilbertSign_eq_one_iff {B : HilbertPairing K 2} (a b : Kˣ) :
    hilbertSign B a b = 1 ↔ B.symbol a b = 1 :=
  (MulEquiv.ofBijective (signToRoots K) (signToRoots_bijective K)).symm.map_eq_one_iff

private theorem sign_eq_of_one_iff {x y : SignGroup} (h : x=1 ↔ y=1) : x=y :=
  (by decide : ∀ a b : SignGroup, (a=1 ↔ b=1) → a=b) x y h

theorem hilbertSign_comm {B : HilbertPairing K 2} (hB : B.IsLocalHilbertPairing) (a b : Kˣ) :
    hilbertSign B a b = hilbertSign B b a := by
  apply sign_eq_of_one_iff
  rw [hilbertSign_eq_one_iff,hilbertSign_eq_one_iff]
  exact (congrArg (· = 1) (hB.2.1 (powerClass K 2 a) (powerClass K 2 b))).to_iff.trans inv_eq_one

theorem hilbertSign_self {B : HilbertPairing K 2} (hB : B.IsLocalHilbertPairing) (a : Kˣ) :
    hilbertSign B a a = hilbertSign B a (-1) := by
  have h : hilbertSign B a ((-1)*a) = 1 :=
    (hilbertSign_eq_one_iff _ _).mpr ((hilbert_symbol_one_iff_binary_norm B hB _ _).mpr
      ⟨0,1,by simp⟩)
  rw [map_mul] at h
  exact (by decide : ∀ x y : SignGroup, x*y=1 → y=x) _ _ h

variable (v : Valuation K Γ)
local notation "O" => v.integer
local notation "κ" => ResidueField v.integer

/-- The tame symbol of two elements written as unit times uniformizer power. -/
def angularTame (u w : Oˣ) (m n : ℤ) : κˣ :=
  (-1)^(m*n) * (residueUnit v u)^n / (residueUnit v w)^m

theorem hilbertSign_tame [Finite κ] (hκ : ringChar κ ≠ 2)
    (B : HilbertPairing K 2) (hB : B.IsLocalHilbertPairing)
    (π : Kˣ) (hπ : v (π:K) = WithZero.exp (-1:ℤ))
    (liftSq : ∀ u : Oˣ, IsSquare (residueUnit v u : κ) → IsSquare (fieldUnit v u : K))
    (u w : Oˣ) (m n : ℤ) :
    hilbertSign B (fieldUnit v u * π^m) (fieldUnit v w * π^n) =
      residueBit κ (angularTame v u w m n) := by
  have uu : hilbertSign B (fieldUnit v u) (fieldUnit v w) = 1 :=
    (hilbertSign_eq_one_iff _ _).mpr ((hilbert_symbol_one_iff_binary_norm B hB _ _).mpr
      (unit_binary_norm v hκ liftSq u w))
  have pu (s : Oˣ) : hilbertSign B π (fieldUnit v s) = residueBit κ (residueUnit v s) := by
    apply sign_eq_of_one_iff
    rw [hilbertSign_eq_one_iff,hilbert_symbol_one_iff_binary_norm B hB,
      uniformizer_unit_binary_norm v π hπ liftSq,residueBit_eq_one_iff]
  have up : hilbertSign B (fieldUnit v u) π = residueBit κ (residueUnit v u) :=
    (hilbertSign_comm hB _ _).trans (pu u)
  have pp : hilbertSign B π π = residueBit κ (-1) := by
    rw [hilbertSign_self hB]
    simpa [fieldUnit,residueUnit] using pu (-1)
  unfold angularTame
  simp only [map_mul,map_zpow,MonoidHom.mul_apply,MonoidHom.zpow_apply,uu,up,pu,pp,
    map_div,one_mul,mul_zpow,← zpow_mul]
  rw [div_eq_mul_inv,show ∀ x : SignGroup, x⁻¹=x by decide]
  let a : SignGroup := residueBit κ (residueUnit v u) ^ n
  let b : SignGroup := residueBit κ (-1) ^ (m*n)
  let c : SignGroup := residueBit κ (residueUnit v w) ^ m
  change c * (a * b) = b * a * c
  rw [mul_comm c _,mul_comm a b]

theorem squareClassCup_zero_iff_tame_square [NeZero (2:SeparableClosure K)] [Finite κ]
    (hκ : ringChar κ ≠ 2) (B : HilbertPairing K 2) (hB : B.IsLocalHilbertPairing)
    (π : Kˣ) (hπ : v (π:K) = WithZero.exp (-1:ℤ))
    (liftSq : ∀ u : Oˣ, IsSquare (residueUnit v u : κ) → IsSquare (fieldUnit v u : K))
    (u w : Oˣ) (m n : ℤ) :
    squareClassCup K (QuotientGroup.mk (fieldUnit v u*π^m))
      (QuotientGroup.mk (fieldUnit v w*π^n)) = 0 ↔ IsSquare (angularTame v u w m n : κ) := by
  rw [← hilbert_symbol_one_iff_cup_zero B hB]
  change B.symbol _ _ = 1 ↔ _
  rw [← hilbertSign_eq_one_iff,hilbertSign_tame v hκ B hB π hπ liftSq,residueBit_eq_one_iff]

end
end Fpt.BrauerReciprocity
