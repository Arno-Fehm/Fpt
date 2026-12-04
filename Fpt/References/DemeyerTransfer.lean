import Fpt.References.DemeyerInterfaces
import Fpt.References.Demeyer
import Fpt.References.PolynomialCoordinateFormula

/-! Demeyer's finite-field conclusion from the native numerical
interpretation and prime-field polynomial evaluation. All quantified
elements and all formula witnesses here belong to κ[T]. -/

namespace Fpt.DemeyerNative
noncomputable section
open Polynomial

theorem dprm_of_native_evaluation {p : ℕ} [hp : Fact p.Prime] (hN : Numerical p)
    {E : EFormula (Fin 3)}
    (hE : ∀ (k : Type) [Field k] [Finite k] [CharP k p] (f : Polynomial (ZMod p)) (x : Polynomial k),
      E.Realize ![X^(Encoding.code f),x,X] ↔ x = f.map (ZMod.castHom (dvd_refl p) k)) :
    Demeyer.PolynomialDPRM p := by
  intro k _ _ _ _ _ a ha n s hs
  classical
  let : Primcodable (ZMod p) := Primcodable.ofEquiv _ (Fintype.equivFin (ZMod p))
  let B := PowerBasis.ofAdjoinSimpleEqTop ((Algebra.IsAlgebraic.isAlgebraic a).isIntegral (K := ZMod p)) ha
  have hB : B.gen=a := PowerBasis.ofAdjoinSimpleEqTop_gen _ _
  let d := B.dim
  obtain ⟨H,hH⟩ := hN _ (PowerBasisCodes.tuple_ce (p := p) (d := d) a s hs)
  obtain ⟨χ,hχ⟩ := PowerBasisCodes.coordinateFormula (Polynomial k) n d E H
  refine ⟨χ,?_⟩
  have hcast : ZMod.castHom (dvd_refl p) k = algebraMap (ZMod p) k := Subsingleton.elim _ _
  intro x
  simp only [hχ,Sum.elim_inl,Sum.elim_inr,Fractions.polynomialParams]
  constructor
  · rintro ⟨c,y,hA,hVal,hx⟩
    obtain ⟨z,hc,hsz⟩ := (hH k c).mp hA
    have hy (j : Fin (n*d)) : y j = (Encoding.decode p (z j)).map (algebraMap (ZMod p) k) := by
      rw [←hcast,←hE k]
      simpa only [Encoding.code_decode,←hc] using hVal j
    have he : x = PowerBasisCodes.tuple (p := p) a z := by
      funext j
      simpa [PowerBasisCodes.tuple,PowerBasisCodes.assemble,hy] using hx j
    rwa [he]
  · intro hx
    obtain ⟨z,hz⟩ := PowerBasisCodes.tuple_onto (p := p) B x
    rw [hB] at hz
    refine ⟨fun j => X^(z j),fun j => (Encoding.decode p (z j)).map (algebraMap (ZMod p) k),
      (hH k _).mpr ⟨z,fun _ => rfl,hz ▸ hx⟩,?_,?_⟩
    · intro j
      have he := (hE k (Encoding.decode p (z j)) _).mpr (show
        (Encoding.decode p (z j)).map (algebraMap (ZMod p) k) = (Encoding.decode p (z j)).map (ZMod.castHom (dvd_refl p) k) by rw [hcast])
      simpa only [Encoding.code_decode] using he
    · intro j
      simpa [PowerBasisCodes.tuple,PowerBasisCodes.assemble] using congrFun hz.symm j

end
end Fpt.DemeyerNative
