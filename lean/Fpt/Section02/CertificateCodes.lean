import Fpt.Section02.CoefficientCertificates
import Fpt.Section02.ComputableCodes

/-! Uniform arity and ordering of the polynomial outputs in Lemma 2.29. -/
namespace Fpt.CoefficientCertificates
noncomputable section
variable {p n : ℕ} [Fact p.Prime]

def headerIndex (n : ℕ) (j : Fin 3) : Fin (3+n+n) := (j.castAdd n).castAdd n
def numIndex {n : ℕ} (j : Fin n) : Fin (3+n+n) := (j.natAdd 3).castAdd n
def denomIndex {n : ℕ} (j : Fin n) : Fin (3+n+n) := j.natAdd (3+n)

def Output.toTuple (o : Output p n) : Fin (3+n+n) → Uni p :=
  Fin.append (Fin.append ![o.minpoly,o.S,o.H] o.num) o.denom

def Output.toCodes (o : Output p n) : Fin (3+n+n) → ℕ := Encoding.code ∘ o.toTuple

def outputOfCodes (p n : ℕ) (v : Fin (3+n+n) → ℕ) : Output p n where
  minpoly := Encoding.decode p (v (headerIndex n 0))
  S := Encoding.decode p (v (headerIndex n 1))
  H := Encoding.decode p (v (headerIndex n 2))
  num j := Encoding.decode p (v (numIndex j))
  denom j := Encoding.decode p (v (denomIndex j))

def validCodes (p Q : ℕ) [Fact p.Prime] {n : ℕ} (r : Fin n → RationalExpression p)
    (v : Fin (3+n+n) → ℕ) := Valid Q r (outputOfCodes p n v)

@[simp] theorem outputOfCodes_toCodes (o : Output p n) : outputOfCodes p n o.toCodes = o := by
  cases o
  simp [outputOfCodes, Output.toCodes, Output.toTuple,headerIndex,numIndex,denomIndex]

@[simp] theorem toCodes_outputOfCodes (v : Fin (3+n+n) → ℕ) : (outputOfCodes p n v).toCodes = v := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) i
    · fin_cases k <;> simp [Output.toCodes,Output.toTuple,outputOfCodes, headerIndex]
    · simp [Output.toCodes,Output.toTuple,outputOfCodes,numIndex]
  · simp [Output.toCodes,Output.toTuple,outputOfCodes,denomIndex]

end
end Fpt.CoefficientCertificates
