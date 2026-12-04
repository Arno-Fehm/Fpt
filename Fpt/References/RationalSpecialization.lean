import Fpt.References.DDF
import Fpt.Section01.FiniteDescent
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.Algebra.CharP.Algebra

/-! Specializing the constants of a solution in F(t). This is the part of
Daans--Dittmann--Fehm, Lemma 7.2 used with algebraically closed constants.
For the prime-field coefficients of Section 1, a direct proof specializes
finitely many coefficients at a closed point of a finite-type algebra. -/

namespace Fpt.Specialization
noncomputable section
open Polynomial
open scoped BigOperators
variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem coefficient_model {ι : Type} [Fintype ι] (w : ι → RatFunc F) :
    ∃ S : Subalgebra k F, S.FG ∧ ∃ N D : ι → Polynomial S,
      (∀ j, (N j).map S.val.toRingHom = (w j).num) ∧
      (∀ j, (D j).map S.val.toRingHom = (w j).denom) ∧ (∀ j, (D j).Monic) := by
  classical
  let c := Finset.univ.biUnion (fun j => (w j).num.coeffs ∪ (w j).denom.coeffs)
  let S := Algebra.adjoin k (c : Set F)
  have lift (f : Polynomial F) (hf : f.coeffs ⊆ c) :
      ∃ g : Polynomial S, g.map S.val.toRingHom = f := by
    apply (Polynomial.mem_lifts f).mp
    apply (Polynomial.lifts_iff_coeffs_subset_range _).mpr
    intro a ha
    exact ⟨⟨a,Algebra.subset_adjoin (hf ha)⟩, rfl⟩
  have hcoef (j : ι) {a : F} (ha : a ∈ (w j).num.coeffs ∪ (w j).denom.coeffs) : a ∈ c :=
    Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,ha⟩
  choose N hN using fun j => lift (w j).num (fun a ha => hcoef j (Finset.mem_union_left _ ha))
  choose D hD using fun j => lift (w j).denom (fun a ha => hcoef j (Finset.mem_union_right _ ha))
  refine ⟨S, ⟨c, rfl⟩,N,D,hN,hD,fun j => ?_⟩
  exact Polynomial.monic_of_injective (f := S.val.toRingHom) Subtype.val_injective (by rw [hD j]; exact RatFunc.monic_denom _)

variable {A L : Type} [CommRing A] [Field L]

def polyMap (s : A →+* L) : Polynomial A →+* RatFunc L :=
  (algebraMap (Polynomial L) (RatFunc L)).comp (Polynomial.mapRingHom s)

def baseChange (s : A →+* L) (M : Polynomial A) (hM : M.Monic) :
    Localization.Away M →+* RatFunc L :=
  IsLocalization.Away.lift M (g := polyMap s) (isUnit_iff_ne_zero.mpr
    (RatFunc.algebraMap_ne_zero ((hM.map s).ne_zero)))

@[simp] theorem baseChange_poly (s : A →+* L) (M : Polynomial A) (hM : M.Monic) (f : Polynomial A) :
    baseChange s M hM (algebraMap (Polynomial A) (Localization.Away M) f) =
      algebraMap (Polynomial L) (RatFunc L) (f.map s) := IsLocalization.Away.lift_eq .. 

theorem baseChange_injective (s : A →+* L) (hs : Function.Injective s) (M : Polynomial A) (hM : M.Monic) :
    Function.Injective (baseChange s M hM) := by
  apply (IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers M) _).mpr
  intro x y
  constructor
  · exact congrArg (baseChange s M hM)
  · intro h
    rw [baseChange_poly,baseChange_poly] at h
    exact congrArg _ (Polynomial.map_injective s hs ((RatFunc.algebraMap_injective L) h))

/-- Finite residue field of a nonzero finite-type algebra over a finite field. -/
theorem finite_point (S : Subalgebra k F) (hS : S.FG) [Finite k] :
    ∃ I : Ideal S, I.IsMaximal ∧ Finite (S ⧸ I) := by
  let : Algebra.FiniteType k S := S.fg_iff_finiteType.mp hS
  obtain ⟨I,hI⟩ := Ideal.exists_maximal S
  let : I.IsMaximal := hI
  let := Ideal.Quotient.field I
  let := finite_of_finite_type_of_isJacobsonRing k (S ⧸ I)
  exact ⟨I,hI,Finite.of_equiv _ (Module.finBasis k (S ⧸ I)).equivFun.symm.toEquiv⟩

/-- A field of specified characteristic together with its finiteness proof. -/
structure FiniteFieldModel (p : ℕ) where
  carrier : Type
  [field : Field carrier]
  [finite : Finite carrier]
  [characteristic : CharP carrier p]

attribute [instance] FiniteFieldModel.field FiniteFieldModel.finite FiniteFieldModel.characteristic

private theorem map_eval {A B ι : Type} [CommRing A] [CommRing B] (s : A →+* B) (x : ι → A)
    (f : Term ι) : s (MvPolynomial.eval₂Hom (Int.castRingHom A) x f) =
      MvPolynomial.eval₂Hom (Int.castRingHom B) (s ∘ x) f := by
  have h : s.comp (MvPolynomial.eval₂Hom (Int.castRingHom A) x) =
      MvPolynomial.eval₂Hom (Int.castRingHom B) (s ∘ x) := by ext <;> simp
  exact DFunLike.congr_fun h f

/-- If an integer polynomial has a zero over F(t) with t named, it already
has a zero over a finite constant field of the same characteristic. -/
theorem equation {p : ℕ} [Fact p.Prime] (F : Type) [Field F] [CharP F p]
    [Algebra (ZMod p) F] (e : DDF.Equation (Fin 1))
    (h : e.Holds (fun _ => RatFunc.X : Fin 1 → RatFunc F)) :
    ∃ K : FiniteFieldModel p, e.Holds (fun _ => RatFunc.X : Fin 1 → RatFunc K.carrier) := by
  classical
  obtain ⟨w,hw⟩ := h
  obtain ⟨S,hS,N,D,hN,hD,hmonic⟩ := coefficient_model (k := ZMod p) w
  let M := ∏ j, D j
  have hM : M.Monic := Polynomial.monic_prod_of_monic _ _ (fun j _ => hmonic j)
  let R := Localization.Away M
  let π := algebraMap (Polynomial S) R
  have hunit (j) : IsUnit (π (D j)) :=
    IsLocalization.Away.isUnit_of_dvd M (Finset.dvd_prod_of_mem D (Finset.mem_univ j))
  choose z hz using fun j => (show π (D j) ∣ π (N j) from (hunit j).dvd)
  let x : Fin 1 ⊕ Fin e.witnesses → R := Sum.elim (fun _ => π X) z
  let s := S.val.toRingHom
  have hz' (j) : baseChange s M hM (z j) = w j := by
    have h := congrArg (baseChange s M hM) (hz j)
    change baseChange s M hM (π (N j)) = baseChange s M hM (π (D j) * z j) at h
    simp only [π,R, map_mul,baseChange_poly,s,hN,hD] at h
    rw [← RatFunc.num_div_denom (w j)]
    apply (eq_div_iff (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero _))).mpr
    exact (mul_comm ..).trans h.symm
  have env : baseChange s M hM ∘ x = Sum.elim (fun _ => RatFunc.X : Fin 1 → RatFunc F) w := by
    funext j
    cases j with
    | inl j => simp [x,π,R]
    | inr j => exact hz' j
  have hzero : MvPolynomial.eval₂Hom (Int.castRingHom R) x e.poly = 0 := by
    apply baseChange_injective s Subtype.val_injective M hM
    rwa [map_zero,map_eval,env]
  obtain ⟨I,hI,hfin⟩ := finite_point S hS
  let : I.IsMaximal := hI
  let := Ideal.Quotient.field I
  let L := S ⧸ I
  let : Finite L := hfin
  let : CharP L p := charP_of_injective_algebraMap (algebraMap (ZMod p) L).injective p
  let K : FiniteFieldModel p := ⟨L⟩
  let g := baseChange (Ideal.Quotient.mk I) M hM
  refine ⟨K,g ∘ z, ?_⟩
  have hx : g ∘ x = Sum.elim (fun _ => RatFunc.X : Fin 1 → RatFunc L) (g ∘ z) := by
    funext j
    cases j with
    | inl j => simp [g,x,π,R,Function.comp_def]
    | inr j => rfl
  change MvPolynomial.eval₂Hom (Int.castRingHom (RatFunc L)) _ e.poly = 0
  rw [← hx,← map_eval,hzero,map_zero]

end
end Fpt.Specialization
