import Fpt.References.BrauerReciprocity.TameFiniteAngular
import Fpt.References.BrauerReciprocity.LocalInfinityGenerators

/-! Uniformizers, angular units, and residue-field norms for all closed
points of the rational function field, including infinity. -/

namespace Fpt.BrauerReciprocity
open Fpt.CompletedPlace IsLocalRing
noncomputable section
attribute [local instance] Classical.decEq
variable {k : Type} [Field k]
local notation "K(" v ")" => FieldAt (tamePlaceEquiv v)
local notation "O(" v ")" => integers (K(v))
local notation "κ(" v ")" => ResidueField O(v)

def tameUniformizer (v : SymbolPlaces k) : K(v)ˣ := match v with
  | none => infinityUniformizer k
  | some p => finiteUniformizer p

theorem tameUniformizer_value (v : SymbolPlaces k) :
    Valued.v (tameUniformizer v : K(v)) = WithZero.exp (-1:ℤ) := by
  cases v with
  | none => exact infinityUniformizer_value (k:=k)
  | some p => exact finiteUniformizer_value p

def tameAngular (v : SymbolPlaces k) (g : Generator k) : O(v)ˣ := match v with
  | some p => finiteAngular p g
  | none => match g with
    | .inl a => infinityConstantAngular a
    | .inr p => infinityPrimeAngular p.val p.property.2

theorem tameAngular_decomposition (v : SymbolPlaces k) (g : Generator k) :
    Units.map (inclusion (tamePlaceEquiv v)).toMonoidHom (genUnit g) =
      fieldUnit Valued.v (tameAngular v g) * tameUniformizer v ^ generatorOrder v g := by
  cases v with
  | some p => exact finiteAngular_decomposition p g
  | none =>
    cases g with
    | inr p => exact infinityPrime_decomposition p
    | inl a =>
      apply (infinityConstantAngular_field a).symm.trans
      exact (mul_one _).symm.trans (congrArg (_ * ·) (zpow_zero (infinityUniformizer k)).symm)

def residueNorm (v : SymbolPlaces k) : κ(v)ˣ →* kˣ := match v with
  | none => Units.map (infinityResidueEquiv k).symm.toMonoidHom
  | some p => finiteResidueNorm p

theorem residueNorm_angular [Finite k] (v : SymbolPlaces k) (g : Generator k) :
    residueNorm v (residueUnit Valued.v (tameAngular v g)) = angularNorm v g := by
  cases v with
  | some p => exact finiteResidueNorm_angular p g
  | none =>
    cases g with
    | inl a =>
      change Units.map _ (residueUnit _ (infinityConstantAngular a)) = a
      rw [infinityConstantAngular_residue]
      exact Units.ext ((infinityResidueEquiv k).symm_apply_apply (a:k))
    | inr p =>
      change Units.map _ (residueUnit _ (infinityPrimeAngular p.val p.property.2)) = 1
      rw [infinityPrimeAngular_residue,map_one]

theorem residueNorm_sign [Finite k] (v : SymbolPlaces k) :
    residueNorm v (-1) = (-1:kˣ)^residueDegree v := by
  have minus : residueUnit Valued.v (tameAngular v (.inl (-1:kˣ))) = -1 := by
    cases v with
    | none =>
      change residueUnit _ (infinityConstantAngular (-1:kˣ)) = -1
      rw [infinityConstantAngular_residue]
      apply Units.ext
      exact ((infinityResidueEquiv k).map_neg (1:k)).trans (congrArg Neg.neg (map_one _))
    | some p =>
      apply Units.ext
      change residue _ (integralMap (primePlace p) (Polynomial.C (-1:k))) = -1
      simp
  rw [←minus,residueNorm_angular]
  cases v <;> simp [angularNorm,residueDegree]

theorem residueNorm_bit [Finite k] (odd : ringChar k≠2) (v : SymbolPlaces k) [Finite κ(v)] (u : κ(v)ˣ) :
    residueBit k (residueNorm v u) = residueBit κ(v) u := by
  cases v with
  | none =>
    let : Finite (ResidueField (integers (FieldAt (none : Place k)))) := Fpt.MilneLocalEuler.finite_infinity_residue
    exact residueBit_map_equiv (infinityResidueEquiv k).symm u
  | some p =>
    let e := (primeResidueEquiv p).symm
    let : Finite (ResidueField (integers (FieldAt (some (primePlace p) : Place k)))) := finite_completed_residue _
    let : Finite (AdjoinRoot p.val) := Finite.of_equiv _ e.toEquiv
    exact (residueBit_norm odd (Units.map e.toMonoidHom u)).trans (residueBit_map_equiv e u)

end
end Fpt.BrauerReciprocity
