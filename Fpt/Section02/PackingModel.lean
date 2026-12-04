import Fpt.Section02.PackingCanonical
import Fpt.Section02.PowerGeometry
import Fpt.Section02.PackingFirst
import Fpt.Section02.PackingPointCounts

/-! Decoding a field witness first recovers all seven numerical operands
at the same marked place. Their two polynomial tests can then be applied
with the exact height bounds read at that place. -/
namespace Fpt.Encoding
open Polynomial Arithmetic
noncomputable section
variable {p ℓ Q : ℕ} [hp : Fact p.Prime] {Φ : BinaryFormula} {F : EFormula (Fin 3)}
variable {k : Type} [Field k] [Finite k] [CharP k p]

theorem packedTest_sound (hΦ : IsPolePredicate p ℓ Φ) (hQp : IsPower p Q)
    (hQ : 25≤Q) (hF : IsDirectedFrob p F) {u c x : RatFunc k} (hu : ¬IsConstant u)
    {P : Place k} {d : ℕ} (mark : Marked p Q u d P)
    (h : (packedTest p ℓ Q Φ F).Realize ![c,x,u]) :
    ∃ f : Polynomial (ZMod p), P.val c=P.val (g Q u)^(code f) ∧
      x=primeEval p f ((g Q u)^(Pasten.lambda p)) := by
  obtain ⟨cStar,zN,zM,zβ,zCx,zCw,U,V,W,Y,x₁,x₂,hR,hx,hW,hU,hV,hY,_,ht1,hφ1,_,ht2,hφ2⟩ :=
    (packedFormula_iff ..).mp h
  obtain ⟨v,hv,hr⟩ := interpreted_sound hΦ hQp hQ hF (packingFormula p Q)
    ![c,cStar,zN,zM,zβ,zCx,zCw,u] hu mark hR
  obtain ⟨cop,Mpos,βpos,hd₁,hd₂,hsx,hsw⟩ := (packingFormula_iff v).mp hr
  have xBound := (heightTest_sound hΦ hQp hQ hF hu mark
    (show P.val zCx=P.val (g Q u)^(v 5) from hv 5) hx).2
  have wBound := (heightTest_sound hΦ hQp hQ hF hu mark
    (show P.val zCw=P.val (g Q u)^(v 6) from hv 6) hW).2
  have hb1 : Power.base Q true u=1+g Q u := by simp [Power.base,add_comm]
  have hb0 : Power.base Q false u=g Q u := by simp [Power.base]
  have hPU : U=(1+g Q u)^(v 2) := by
    rw [← hb1]
    exact Power.powerTest_sound hΦ hQp hQ hF true hu mark
      (show P.val zN=P.val (g Q u)^(v 2) from hv 2) (by simpa only [hb1] using hU)
  have hPV : V=(g Q u)^(v 3) := by
    obtain h' := Power.powerTest_sound hΦ hQp hQ hF false hu mark
      (show P.val zM=P.val (g Q u)^(v 3) from hv 3) (by simpa only [hb0] using hV)
    simpa only [hb0] using h'
  have hPY : Y=(g Q u)^(v 4) := by
    obtain h' := Power.powerTest_sound hΦ hQp hQ hF false hu mark
      (show P.val zβ=P.val (g Q u)^(v 4) from hv 4) (by simpa only [hb0] using hY)
    simpa only [hb0] using h'
  rw [hPU,hPV] at ht1
  have hw := packed_first_test hΦ hQp hQ hu wBound cop Mpos (decode p (v 1)) hd₁ hsw ht1 hφ1
  rw [hPY,hw] at ht2
  exact ⟨decode p (v 0),by simpa only [code_decode] using (show P.val c=P.val (g Q u)^(v 0) from hv 0),
    packed_second_test hΦ hQp hQ hu xBound βpos (decode p (v 0)) (decode p (v 1)) hd₂ hsx ht2 hφ2⟩

end
end Fpt.Encoding
