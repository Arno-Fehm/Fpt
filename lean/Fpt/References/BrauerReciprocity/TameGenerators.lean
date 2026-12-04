import Fpt.References.BrauerReciprocity.TameFactorization
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.PrincipalIdealDomain

/-! Norms of the tame symbols of two generators of k(T)ˣ, with the
coordinate at `none` belonging to infinity. The sum in additive notation
is the product of the residue-field norms in kˣ. -/

namespace Fpt.BrauerReciprocity
open Polynomial
noncomputable section
attribute [local instance] Classical.decEq
variable {k : Type*} [Field k]
abbrev SymbolPlaces (k : Type*) [Field k] := Option (ClosedPoint k)
abbrev TameVector (k : Type*) [Field k] := SymbolPlaces k →₀ Additive kˣ

theorem closedPoint_coprime (p q : ClosedPoint k) (h : p≠q) : IsCoprime p.val q.val := by
  apply (p.property.1.isCoprime_or_dvd q.val).resolve_right
  intro d
  apply h
  apply Subtype.ext
  have a := (Irreducible.dvd_irreducible_iff_associated p.property.1 q.property.1).mp d
  exact p.property.2.normalize_eq_self.symm.trans ((normalize_eq_normalize_iff.mpr ⟨a.dvd,a.symm.dvd⟩).trans q.property.2.normalize_eq_self)

def resUnit (p q : ClosedPoint k) (h : p≠q) : kˣ :=
  Units.mk0 _ (show resultant p.val q.val ≠ 0 from
    fun e => ((resultant_eq_zero_iff.mp e).2 (closedPoint_coprime p q h)))

theorem resUnit_swap (p q : ClosedPoint k) (h : p≠q) :
    resUnit p q h = (-1:kˣ)^(p.val.natDegree*q.val.natDegree) * resUnit q p h.symm :=
  Units.ext (by simpa only [resUnit,Units.val_mk0,Units.val_mul,Units.val_pow_eq_pow_val,Units.val_neg,Units.val_one]
    using (resultant_comm p.val q.val p.val.natDegree q.val.natDegree))

def symbolCoordinate (p : SymbolPlaces k) (a : kˣ) : TameVector k := Finsupp.single p (Additive.ofMul a)

def constantPrime (a : kˣ) (p : ClosedPoint k) : TameVector k :=
  symbolCoordinate (some p) (a^p.val.natDegree) - symbolCoordinate none (a^p.val.natDegree)

def generatorSymbols : Generator k → Generator k → TameVector k
  | .inl _, .inl _ => 0
  | .inl a, .inr p => constantPrime a p
  | .inr p, .inl a => -constantPrime a p
  | .inr p, .inr q =>
    if h : p=q then
      symbolCoordinate (some p) ((-1:kˣ)^p.val.natDegree) -
        symbolCoordinate none ((-1:kˣ)^p.val.natDegree)
    else
      symbolCoordinate (some q) (resUnit q p (Ne.symm h)) -
        symbolCoordinate (some p) (resUnit p q h) +
        symbolCoordinate none ((-1:kˣ)^(p.val.natDegree*q.val.natDegree))

def total {I A : Type*} [AddCommGroup A] : (I →₀ A) →+ A :=
  Finsupp.liftAddHom fun _ => AddMonoidHom.id A

@[simp] theorem total_coordinate (p : SymbolPlaces k) (a : kˣ) :
    total (symbolCoordinate p a) = Additive.ofMul a := by
  simp [symbolCoordinate,total]

theorem generator_product_formula (x y : Generator k) : total (generatorSymbols x y)=0 := by
  rcases x with a | p <;> rcases y with b | q
  · exact map_zero _
  · simp [generatorSymbols,constantPrime]
  · simp [generatorSymbols,constantPrime]
  · by_cases eq : p=q
    · simp [generatorSymbols,eq]
    · simp only [generatorSymbols,dite_eq_right eq,map_add,map_sub,total_coordinate]
      have h := congrArg Additive.ofMul (resUnit_swap p q eq)
      change Additive.ofMul (resUnit p q eq) = Additive.ofMul ((-1:kˣ)^_) + Additive.ofMul (resUnit q p (Ne.symm eq)) at h
      rw [h]
      abel

end
end Fpt.BrauerReciprocity
