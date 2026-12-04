import Fpt.References.GeometricBaseChange
import Fpt.References.ProjectiveLinePlaces

/-! Simple geometric zeros of a separable polynomial evaluated at a
separating rational function. Points are counted individually over the
algebraic closure, with the normalized orders on the original field. -/
namespace Fpt
open Polynomial
noncomputable section
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Finite k] [CharP k p]

theorem simple_fiber_places {v : RatFunc k} (hs : ¬HasRootAtDepth p v 1)
    (G : Polynomial k) (hG : G.Separable) :
    ∃ S : Finset (AlgebraicClosure k), (G.natDegree-4)*height v ≤ S.card ∧
    ∀ t ∈ S, (geometricPlace (k := k) t).Regular v ∧
      (geometricPlace (k := k) t).val (aeval v G) = WithZero.exp (-1 : ℤ) := by
  classical
  let L := AlgebraicClosure k
  let i := algebraMap k L
  let A := v.num.map i
  let B := v.denom.map i
  let J := G.map i
  let Y := J.roots.toFinset
  let S := ProjectiveLine.affineSimplePreimages A B Y
  have hJ : J.Separable := hG.map
  have hcard : Y.card = G.natDegree := by
    rw [Multiset.toFinset_card_of_nodup (nodup_roots hJ),IsAlgClosed.card_roots_eq_natDegree,
      natDegree_map]
  have hc : IsCoprime A B := v.isCoprime_num_denom.map (Polynomial.mapRingHom i)
  have hW : ProjectiveLine.wronskian A B ≠ 0 := by
    rw [show ProjectiveLine.wronskian A B = _ from projectiveLineWronskian_map i _ _]
    exact Polynomial.map_ne_zero (wronskian_ne_zero_of_no_pth_root
      (fun x he => hs ⟨x,by simpa using he⟩))
  refine ⟨S,?_,?_⟩
  · have hn := ProjectiveLine.affineSimplePreimages_bound hc hW Y
    have hh : max A.natDegree B.natDegree = height v := by simp [A,B,height]
    rw [hcard,hh] at hn
    change _ ≤ S.card + _ at hn
    rw [Nat.sub_mul]
    omega
  intro t ht
  obtain ⟨y,hy,ht⟩ := Finset.mem_biUnion.mp ht
  obtain ⟨hrt,hm⟩ := Finset.mem_filter.mp ht
  let H := A-C y*B
  have hn : H ≠ 0 := ProjectiveLine.fiber_nonzero hW (some y)
  have hr : H.IsRoot t := (mem_roots hn).mp (Multiset.mem_toFinset.mp hrt)
  have hder : ¬H.derivative.IsRoot t := by
    intro h
    have hg := (one_lt_rootMultiplicity_iff_isRoot hn).mpr ⟨hr,h⟩
    exact Nat.lt_irrefl 1 (hm ▸ hg)
  have hA : A.eval t = y*B.eval t := by simpa [H,IsRoot.def,sub_eq_zero] using hr
  have hB : B.eval t ≠ 0 := by
    intro hz
    obtain ⟨a,b,e⟩ := hc
    have he := congrArg (Polynomial.eval t) e
    simp [hA,hz] at he
  have hrB : aeval t v.denom ≠ 0 := by
    simpa [B,i,aeval_def,eval_map] using hB
  have hv := geometricPlace_regular t hrB
  refine ⟨hv,?_⟩
  let w := liftConstants i v
  let P : Place L := geometricPlace t
  have hreg : P.Regular w := by
    unfold Place.Regular
    rw [show P.val w = _ from geometricPlace_lift t v]
    exact hv
  have hB' : P.val (algebraMap L[X] (RatFunc L) B) = 1 :=
    geometricPlace_unit t (by simpa using hB)
  have hH : P.val (algebraMap L[X] (RatFunc L) H) = WithZero.exp (-1 : ℤ) :=
    geometricPlace_simple t (by simpa [IsRoot.def] using hr) (by simpa [IsRoot.def] using hder)
  have he : w-RatFunc.C y =
      algebraMap L[X] (RatFunc L) H / algebraMap L[X] (RatFunc L) B := by
    have hvfrac := congrArg (liftConstants i) v.num_div_denom
    simp only [map_div₀,liftConstants_poly] at hvfrac
    change algebraMap _ _ A / algebraMap _ _ B = w at hvfrac
    rw [← hvfrac]
    have hbn : algebraMap L[X] (RatFunc L) B ≠ 0 :=
      RatFunc.algebraMap_ne_zero (Polynomial.map_ne_zero v.denom_ne_zero)
    simp only [H,map_sub,map_mul,RatFunc.algebraMap_C]
    field_simp
  have hlin : P.val (w-RatFunc.C y) = WithZero.exp (-1 : ℤ) := by
    rw [he,map_div₀,hH,hB',div_one]
  have hroot : J.IsRoot y := (mem_roots hJ.ne_zero).mp (Multiset.mem_toFinset.mp hy)
  obtain ⟨K,hK⟩ := (dvd_iff_isRoot.mpr hroot)
  have hK' : K.eval y ≠ 0 := by
    have hd := hJ.aeval_derivative_ne_zero (show aeval y J = 0 by simpa [IsRoot.def] using hroot)
    simpa [hK,derivative_mul] using hd
  have huK : P.val (aeval w K) = 1 := geometric_value_at_residue t hreg
    (hlin.trans_lt (WithZero.exp_lt_one_iff.mpr (by decide))) K hK'
  rw [← geometricPlace_lift t (aeval v G),liftConstants_aeval]
  change P.val (aeval w J) = _
  rw [hK,map_mul,map_sub,aeval_X,aeval_C,map_mul,huK,mul_one]
  exact hlin

end
end Fpt
