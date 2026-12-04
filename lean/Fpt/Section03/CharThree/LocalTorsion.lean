import Fpt.Section03.CharThree.LocalTorsionAction
import Fpt.Section03.General.FiniteTorsionAction
import Fpt.Section03.General.LocalAffineVanishing

/-! The full decomposition-group cohomology vanishes at a simple sign
prime. The module consists of the actual geometric points killed by two,
and the result holds for every nonzero local twisting multiplier. -/

namespace Fpt.CharThree
noncomputable section
open Polynomial CompletedPlace Fpt.JointImage Fpt.EllipticGalois Fpt.Kummer
attribute [local instance] Classical.decEq

variable {k : Type} [Field k] [Finite k] [CharP k 3]

theorem simple_sign_cocycle_principal {P a : k[X]} (hp : Irreducible P) (hd : P∣a) (hs : ¬P^2∣a)
    {t : FieldAt (some (primePlace hp) : Place k)} (ht : t≠0) :
    let K := FieldAt (some (primePlace hp) : Place k)
    let a₀ := polynomialMap (some (primePlace hp)) a
    let S := SeparableClosure K
    let V := GeometricTwoTorsion a₀ t S
    ∀ c : (S ≃ₐ[K] S) → V, Continuous c → (∀ g h, c (g*h)=c g+g • c h) →
      ∃ q : V, ∀ g, c g=g • q-q := by
  let ν := primePlace hp
  let K := FieldAt (some ν : Place k)
  let a₀ := polynomialMap (some ν : Place k) a
  let S := SeparableClosure K
  let V := GeometricTwoTorsion a₀ t S
  let G := S ≃ₐ[K] S
  let : CharP K 3 := ((inclusion (some ν : Place k)).charP_iff_charP 3).mp inferInstance
  have ha : a₀≠0 := by
    intro e
    have hv := value_of_simple_prime hp hd hs
    change Valued.v a₀=WithZero.exp (-1:ℤ) at hv
    rw [e,map_zero] at hv
    exact WithZero.exp_ne_zero hv.symm
  let e : {v : V // v≠0} ≃ Fin 3 := torsionLabels ha ht
  let : Finite {v : V // v≠0} := Finite.of_equiv (Fin 3) e.symm
  let : Finite V := Finite.of_equiv _ (Equiv.optionSubtypeNe (0:V))
  let : ContinuousSMul G V := continuous_geometric_torsion K a₀ t
  let E := finiteImageThreeAction G V e (geometric_torsion_transitive hp hd hs ht)
  let ρ := finiteRepresentation G V
  have two (x : V) : 2 • x=0 := Subtype.ext x.property
  change ∀ c : G → V, Continuous c → (∀ g h, c (g*h)=c g+g • c h) → ∃ q : V, ∀ g, c g=g • q-q
  intro c hcont hc
  exact local_principal ν E two ρ (finiteRepresentation_surj G V)
    (open_finiteRepresentation_kernel G V) c hcont hc

/-- The local H¹ occurring in the Kummer and Selmer definitions is zero at
either distinguished prime, also after an arbitrary quadratic twist. -/
theorem simple_sign_hOneTwo {P a : k[X]} (hp : Irreducible P) (hd : P∣a) (hs : ¬P^2∣a)
    {t : FieldAt (some (primePlace hp) : Place k)} (ht : t≠0) :
    let K := FieldAt (some (primePlace hp) : Place k)
    let a₀ := polynomialMap (some (primePlace hp)) a
    Subsingleton (HOneTwo (geometricCoboundary (K:=K) (shortModel (t^2*a₀) (t^3*a₀)))) :=
  subsingleton_hOneTwo_of_principal _ _ t (simple_sign_cocycle_principal hp hd hs ht)

end
end Fpt.CharThree
