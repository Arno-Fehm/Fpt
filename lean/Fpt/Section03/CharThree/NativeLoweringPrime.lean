import Fpt.Section03.General.LoweringPrime
import Fpt.Section03.CharThree.LocalCubicCohomology
import Fpt.Section03.CharThree.LocalCubicCounts
import Fpt.Section03.CharThree.NativePrimeEffects

/-! The actual prime of the simultaneous Selmer-lowering argument,
applied to the two concrete cubic resolvents and two independent native
cohomology classes. All exceptional places use the same monic generator. -/
namespace Fpt.CharThree
noncomputable section
open Polynomial Fpt.EllipticGalois Fpt.Kummer Fpt.CompletedPlace Fpt.JointImage Fpt.Rosen Fpt.Multiquadratic
attribute [local instance] Classical.decEq
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 140000

variable {k : Type} [Field k] [Finite k] [CharP k 3]
local notation "K" => RatFunc k


/-- The prime-selection step for arbitrary old bad product f; taking
f=A₁A₂md is the application to the pair of quartics. -/
theorem SeparatedCubicParameters.native_prime {P Q f : k[X]} (hP : Irreducible P) (hQ : Irreducible Q)
    (mP : P.Monic) (mQ : Q.Monic) (hf : f≠0) {a b t s : K}
    (D : SeparatedCubicParameters a b ((primePlace hP).valuation K) ((primePlace hQ).valuation K))
    (ht : t≠0) (hs : s≠0)
    (x y : lowerGlobal a t)
    (hx : x≠0) (hy : y≠0) (hne : x≠y) (lower : ℕ) :
    Nonempty (NativePrimeEffects a b t s x y P Q f lower) := by
  classical
  obtain ⟨c,ns,l,rad,det,old⟩ := old_prime_radicals hP hQ mP mQ hf
  let zeta := restriction l (fun z hz => (rad z hz).2.2)
  let ρ := cubicRestriction a D.first_ne
  let π := cubicRestriction b D.second_ne

  let W := GeometricTwoTorsion b s (cubicResolvent b).SplittingField
  obtain ⟨z,w,hz,hw,npz,npw,npzw⟩ := cubic_independent_representatives D.first_ne ht x y hx hy hne
  let A := cubicCocycle D.first_ne ht z
  let B := cubicCocycle D.first_ne ht w
  have hA := cubicCocycle_crossed D.first_ne ht z
  have hB := cubicCocycle_crossed D.first_ne ht w
  obtain ⟨g,ag,bg,line,nofix,sur,sg⟩ := D.prescribed ht hs l rad A B hA hB npz npw npzw
  let O := oldBadPrimes f P Q
  have irr (i : O) : Irreducible i.val := (oldBadPrimes_spec hf i).1
  have mon (i : O) : i.val.Monic := (oldBadPrimes_spec hf i).2.1
  have hop := fullRepresentation_open ρ π zeta A B hA hB (cubicRestriction_open D.first_ne)
    (cubicRestriction_open D.second_ne) (radicalRestriction_open l _)
    (cubicCocycle_zero_open D.first_ne ht z) (cubicCocycle_zero_open D.first_ne ht w)
  obtain ⟨p,hi,hm,lg,good,ev,inf,olds,za,nb,u,co,fx,_,powers,_⟩ :=
    lowering_prime (W:=W) ρ π zeta A B hA hB hop g ag bg line nofix sur sg
      (fun i : O => i.val) mon irr ns det old (f*P*Q) (mul_ne_zero (mul_ne_zero hf hP.ne_zero) hQ.ne_zero) lower
  let v := (some (primePlace hi) : Place k)
  let j := inclusion v
  let : CharP (FieldAt v) 3 := charP_of_injective_ringHom j.injective 3
  refine ⟨⟨p,hi,hm,lg,good,ev,inf,(fun i _ => olds i),?_,?_,?_,?_⟩⟩
  · exact (local_cubic_principal_iff j D.first_ne ht x z hz).mp za
  · exact fun h => nb ((local_cubic_principal_iff j D.first_ne ht y w hw).mpr h)
  · apply rational_two_of_cyclic j D.first_ne ht u _ co
    intro g
    obtain ⟨n,hn,_⟩ := powers g
    exact ⟨n,hn⟩
  · apply rational_one_of_cyclic j D.second_ne hs u _ fx
    intro g
    obtain ⟨n,_,hn⟩ := powers g
    exact ⟨n,hn⟩

end
end Fpt.CharThree
