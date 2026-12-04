import Fpt.References.RosenChebotarev
import Fpt.Section03.General.FrobeniusSquares
import Fpt.Section03.General.OpenGaloisQuotient

/-! Realizing prescribed data of finite Galois representations, while
keeping the auxiliary square roots inside the same Galois extension. -/
namespace Fpt.Rosen
noncomputable section
open Polynomial IntermediateField Fpt.CompletedPlace
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 140000

abbrev AbsGroup (k : Type) [Field k] := Gal(SeparableClosure (RatFunc k)/RatFunc k)
abbrev FiniteModel (k : Type) [Field k] := FiniteGaloisIntermediateField (RatFunc k) (SeparableClosure (RatFunc k))

variable {k : Type} [Field k] [Finite k]

private local instance polyAlg (M : FiniteModel k) : Algebra (Polynomial k) M :=
  ((algebraMap (RatFunc k) M).comp (algebraMap (Polynomial k) (RatFunc k))).toAlgebra

private local instance polyTower (M : FiniteModel k) : IsScalarTower (Polynomial k) (RatFunc k) M :=
  IsScalarTower.of_algebraMap_eq' rfl

private local instance kAlg (M : FiniteModel k) : Algebra k M :=
  ((algebraMap (RatFunc k) M).comp (algebraMap k (RatFunc k))).toAlgebra

private local instance kTower (M : FiniteModel k) : IsScalarTower k (RatFunc k) M :=
  IsScalarTower.of_algebraMap_eq' rfl

/-- The same prime carries the prescribed finite representation, the
honest arithmetic Frobenius and its local interpretation. -/
structure DetectedPrime {D : Type*} [Group D] (r : AbsGroup k →* D) (g : AbsGroup k) where
  model : FiniteModel k
  kernel : model.toIntermediateField.fixingSubgroup=r.ker
  place : FrobeniusPrime k model (g.restrictNormal model)
  localFrob : LocalFrobenius (g.restrictNormal model) place.irreducible

private theorem model_prime (M : FiniteModel k) (g : AbsGroup k) (bad : Polynomial k) (hb : bad≠0) (lower : ℕ) :
    ∃ v : FrobeniusPrime k M (g.restrictNormal M), lower≤v.polynomial.natDegree ∧ ¬v.polynomial∣bad ∧
      LocalFrobenius (g.restrictNormal M) v.irreducible := by
  obtain ⟨v,h₁,h₂,_,h₃⟩ := chebotarev_9_13A k M (g.restrictNormal M) bad hb lower
  exact ⟨v,h₁,h₂,h₃⟩

theorem detected_prime {D : Type*} [Group D] (r : AbsGroup k →* D)
    (ho : IsOpen (r.ker : Set (AbsGroup k))) (g : AbsGroup k)
    (bad : Polynomial k) (hb : bad≠0) (lower : ℕ) :
    ∃ v : DetectedPrime r g, lower≤v.place.polynomial.natDegree ∧ ¬v.place.polynomial∣bad := by
  let H : ClosedSubgroup (AbsGroup k) := ⟨r.ker,r.ker.isClosed_of_isOpen ho⟩
  let M := fixedField H.toSubgroup
  have he : M.fixingSubgroup=H.toSubgroup := InfiniteGalois.fixingSubgroup_fixedField H
  let : H.Normal := r.normal_ker
  have hn : M.fixingSubgroup.Normal := he ▸ inferInstanceAs H.Normal
  let gal : IsGalois (RatFunc k) M := (InfiniteGalois.normal_iff_isGalois M).mp hn
  let fd : FiniteDimensional (RatFunc k) M := (InfiniteGalois.isOpen_iff_finite M).mp (by
    change IsOpen (M.fixingSubgroup : Set (AbsGroup k))
    simpa only [he] using ho)
  let N : FiniteModel k := { toIntermediateField := M, finiteDimensional := fd, isGalois := gal }
  obtain ⟨v,large,good,localF⟩ := model_prime N g bad hb lower
  exact ⟨⟨N,he,v,localF⟩,large,good⟩

namespace DetectedPrime
variable {D : Type*} [Group D] {r : AbsGroup k →* D} {g : AbsGroup k} (v : DetectedPrime r g)

/-- Every auxiliary element detected by the finite representation
belongs to the selected Galois model. -/
theorem contains {x : SeparableClosure (RatFunc k)}
    (fixed : ∀ s : AbsGroup k, r s=1 → s x=x) : x∈v.model.toIntermediateField := by
  rw [← InfiniteGalois.fixedField_fixingSubgroup v.model.toIntermediateField,mem_fixedField_iff]
  intro s hs
  exact fixed s (by rwa [v.kernel] at hs)

/-- A radical fixed by the prescribed element and by the kernel of
the detection map is a square in the residue field of this prime. -/
theorem square_residue (f : Polynomial k) {x : SeparableClosure (RatFunc k)}
    (rad : x^2=algebraMap (RatFunc k) _ (algebraMap (Polynomial k) (RatFunc k) f))
    (fixed : ∀ s : AbsGroup k, r s=1 → s x=x) (target : g x=x) :
    IsSquare (AdjoinRoot.mk v.place.polynomial f) := by
  let y : v.model := ⟨x,v.contains fixed⟩
  apply v.place.square_of_fixed (y:=y)
  · exact Subtype.ext rad
  · apply Subtype.ext
    exact (AlgEquiv.restrictNormalHom_apply v.model.toIntermediateField g y).trans target

private theorem transfer_cyclic {H G N D : Type*} [Group H] [Group G] [Group N] [Group D]
    (u : H →* G) (f : G →* N) (r : G →* D) (g : G) (I : Subgroup H)
    (sur : Function.Surjective f) (ker : f.ker=r.ker)
    (localF : ∃ h : N, ∃ t : H, f (u t)=h*(f g)*h⁻¹ ∧
      (∀ w : H, ∃ n : ℕ, f (u w)=(f (u t))^n) ∧ I≤(f.comp u).ker) :
    ∃ h : G, ∃ t : H, r (u t)=r (h*g*h⁻¹) ∧
      (∀ w : H, ∃ n : ℕ, r (u w)=(r (u t))^n) ∧ I≤(r.comp u).ker := by
  have same (x y : G) (e : f x=f y) : r x=r y := by
    have hk : x*y⁻¹∈f.ker := by rw [MonoidHom.mem_ker,map_mul,map_inv,e,mul_inv_cancel]
    rwa [ker,MonoidHom.mem_ker,map_mul,map_inv,mul_inv_eq_one] at hk
  obtain ⟨h,t,hit,cyc,inert⟩ := localF
  obtain ⟨s,hs⟩ := sur h
  refine ⟨s,t,same _ _ (hit.trans (by rw [map_mul,map_mul,map_inv,hs])),fun w => ?_,?_⟩
  · obtain ⟨n,hn⟩ := cyc w
    rw [← map_pow] at hn
    exact ⟨n,(same _ _ hn).trans (map_pow r _ _)⟩
  · intro w hw
    have hz : f (u w)=1 := inert hw
    exact (same _ 1 (hz.trans (map_one f).symm)).trans (map_one r)

/-- On the chosen completion restriction to the whole finite
representation has cyclic image generated by a conjugate of the
prescribed element and annihilates absolute inertia. -/
theorem local_representation :
    let ν := CharThree.primePlace v.place.irreducible
    let u := CompletedPlace.placeRestriction ν
    ∃ h : AbsGroup k, ∃ t,
      r (u t)=r (h*g*h⁻¹) ∧ (∀ w, ∃ n : ℕ, r (u w)=(r (u t))^n) ∧
      CompletedPlace.absoluteInertia ν≤(r.comp u.toMonoidHom).ker := by
  let N := v.model
  let f : AbsGroup k →* Gal(N/RatFunc k) := AlgEquiv.restrictNormalHom N
  let ν := CharThree.primePlace v.place.irreducible
  let u := CompletedPlace.placeRestriction ν
  have eq : f.ker=r.ker := N.toIntermediateField.restrictNormalHom_ker.trans v.kernel
  exact transfer_cyclic u.toMonoidHom f r g (CompletedPlace.absoluteInertia ν)
    (AlgEquiv.restrictNormalHom_surjective (SeparableClosure (RatFunc k))) eq v.localFrob

/-- A quadratic radical that is fixed by the entire kernel of an
auxiliary representation. -/
def RadicalDetected {U : Type*} [Group U] (t : AbsGroup k →* U) (f : Polynomial k) : Prop :=
  ∃ y : SeparableClosure (RatFunc k),
    y^2=algebraMap (RatFunc k) _ (algebraMap (Polynomial k) (RatFunc k) f) ∧
      ∀ s : AbsGroup k, t s=1 → s y=y

theorem old_squares [CharP k 3] {U : Type*} [Group U] (t : AbsGroup k →* U)
    (detect : r.ker≤t.ker) (atTarget : t g=1) {ι : Type*}
    (b : ι → Polynomial k) (monic : ∀ i, (b i).Monic) (irr : ∀ i, Irreducible (b i))
    (different : ∀ i, ¬v.place.polynomial∣b i) {a : k} (ns : ¬IsSquare a)
    (c : RadicalDetected t (C a)) (aux : ∀ i, RadicalDetected t (b i)) :
    Even v.place.polynomial.natDegree ∧ IsSquare (polynomialMap (none : Place k) v.place.polynomial) ∧
      ∀ i, IsSquare (polynomialMap (some (CharThree.primePlace (irr i)) : Place k) v.place.polynomial) := by
  have fixed (f : Polynomial k) (hf : RadicalDetected t f) :
      ∃ y : v.model, y^2=algebraMap (Polynomial k) v.model f ∧ g.restrictNormal v.model y=y := by
    obtain ⟨z,hz,hz'⟩ := hf
    let w : v.model := ⟨z,v.contains (fun s hs => hz' s (detect hs))⟩
    exact ⟨w,Subtype.ext hz,Subtype.ext ((AlgEquiv.restrictNormalHom_apply v.model.toIntermediateField g w).trans
      (hz' g atTarget))⟩
  exact v.place.auxiliary_squares b monic irr different ns (fixed _ c) (fun i => fixed _ (aux i))

end DetectedPrime

/-- Choose one monic prime preserving the old square conditions and
realizing the finite representation in the actual completion. -/
theorem prime_with_old_squares [CharP k 3] {D U : Type*} [Group D] [Group U]
    (r : AbsGroup k →* D) (t : AbsGroup k →* U) (ho : IsOpen (r.ker : Set (AbsGroup k)))
    (detect : r.ker≤t.ker) (g : AbsGroup k) (tg : t g=1) {ι : Type*} [Fintype ι]
    (b : ι → Polynomial k) (monic : ∀ i, (b i).Monic) (irr : ∀ i, Irreducible (b i))
    {a : k} (ns : ¬IsSquare a) (c : DetectedPrime.RadicalDetected t (C a))
    (aux : ∀ i, DetectedPrime.RadicalDetected t (b i)) (bad : Polynomial k) (hb : bad≠0) (lower : ℕ) :
    ∃ (P : Polynomial k) (hi : Irreducible P), P.Monic ∧ lower≤P.natDegree ∧ ¬P∣bad ∧ Even P.natDegree ∧
      IsSquare (polynomialMap (none : Place k) P) ∧
      (∀ i, IsSquare (polynomialMap (some (CharThree.primePlace (irr i)) : Place k) P)) ∧
      let ν := CharThree.primePlace hi
      let u := placeRestriction ν
      ∃ h : AbsGroup k, ∃ s, r (u s)=r (h*g*h⁻¹) ∧ (∀ w, ∃ n : ℕ, r (u w)=(r (u s))^n) ∧
        absoluteInertia ν≤(r.comp u.toMonoidHom).ker := by
  classical
  let avoid := bad*∏ i, b i
  have av : avoid≠0 := mul_ne_zero hb (Finset.prod_ne_zero_iff.mpr (fun i _ => (irr i).ne_zero))
  obtain ⟨v,large,good⟩ := detected_prime r ho g avoid av lower
  have oldgood (i : ι) : ¬v.place.polynomial∣b i := fun dv => good (dv.trans
    (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) bad))
  obtain ⟨even,inf,os⟩ := v.old_squares t detect tg b monic irr oldgood ns c aux
  exact ⟨v.place.polynomial,v.place.irreducible,v.place.monic,large,fun dv => good (dv.trans (dvd_mul_right ..)),
    even,inf,os,v.local_representation⟩

end
end Fpt.Rosen
