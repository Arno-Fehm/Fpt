import Fpt.References.MilneConstant.AbelianImageFactor
import Fpt.References.MilneConstant.GeometricTateReduction
import WeilConjectures.AlgebraicGeometry.SchemeFrobenius

/-! The kernel of Frobenius minus an integer on an abelian variety over a finite
field. Its geometric points represent exactly the corresponding Frobenius
eigenpoints, including the geometric points of every two-power torsion level. -/
namespace Fpt.MilneConstant.TateGraph
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
universe u
noncomputable section
variable {k : Type u} [Field k] [Finite k]

/-- The arithmetic Frobenius morphism on a ground-field scheme. -/
def frobeniusEnd (A : Over (Spec (.of k))) (d : ℕ) : A ⟶ A :=
  Over.homMk (A.hom.absoluteFrobenius d) (A.hom.absoluteFrobenius_comp d)

theorem frobeniusEnd_natural {A B : Over (Spec (.of k))} (f : A ⟶ B) (d : ℕ) :
    f ≫ frobeniusEnd B d = frobeniusEnd A d ≫ f := by
  apply Over.OverMorphism.ext
  change f.left ≫ B.hom.absoluteFrobenius d = A.hom.absoluteFrobenius d ≫ f.left
  exact (by simpa only [Over.w] using
    (Scheme.Hom.absoluteFrobenius_naturality f.left B.hom d).symm)

variable (J : Over (Spec (.of k))) [GrpObj J] [IsAbelianVariety J]

instance (d : ℕ) : IsMonHom (frobeniusEnd J d) := by
  apply isMonHom_of_pointed
  rw [frobeniusEnd_natural]
  have h : frobeniusEnd (𝟙_ (Over (Spec (.of k)))) d = 𝟙 _ := toUnit_unique _ _
  rw [h,Category.id_comp]

/-- Frobenius to the power d minus multiplication by r. -/
def frobeniusDifferenceHom (d : ℕ) (r : ℤ) : J ⟶ J :=
  frobeniusEnd J d / (𝟙 J) ^ r

instance (d : ℕ) (r : ℤ) : IsMonHom (frobeniusDifferenceHom J d r) := by
  apply isMonHom_of_pointed
  change η[J] ≫ (frobeniusEnd J d / (𝟙 J) ^ r) = η[J]
  rw [GrpObj.comp_div, GrpObj.comp_zpow, IsMonHom.one_hom, Category.comp_id]
  change 1 / (1 : 𝟙_ _ ⟶ J) ^ r = 1
  simp

variable {K : Type u} [Field K] [Algebra k K]

omit [GrpObj J] [IsAbelianVariety J] in
theorem frobeniusEnd_point (d : ℕ) (σ : K ≃ₐ[k] K)
    (power : ∀ a : K, σ a = a^(Nat.card k ^ d))
    (x : GPoint (k:=k) (K:=K) ⟶ J) :
    x ≫ frobeniusEnd J d = geometricBaseAut σ ≫ x := by
  apply Over.OverMorphism.ext
  let p := ringChar k
  let h := Nat.log p (Nat.card k)
  have hc : Nat.card k = p ^ h := FiniteField.ringChar_pow_log_card.symm
  have hf := Scheme.isFrobenius_iterateFrobenius (FiniteField.ringChar_prime (k:=k))
    J.left J.hom.natCast_ringChar_eq_zero (h*d)
  have eq := hf x.left (CommRingCat.ofHom σ.toRingHom) (fun a => by
    change σ a = _
    rw [power, hc, pow_mul])
  change x.left ≫ J.hom.absoluteFrobenius d = _
  rw [J.hom.absoluteFrobenius_eq_iterateFrobenius d (FiniteField.ringChar_prime (k:=k)) _ h hc]
  exact eq

/-- A geometric eigenpoint has a unique lift to the actual kernel group scheme. -/
theorem existsUnique_frobeniusEigenpoint (d : ℕ) (r : ℤ) (σ : K ≃ₐ[k] K)
    (power : ∀ a : K, σ a = a^(Nat.card k^d)) (x : GPoint (k:=k) (K:=K) ⟶ J)
    (eigen : geometricBaseAut σ ≫ x = x^r) :
    ∃! y : GPoint (k:=k) (K:=K) ⟶ GrpObj.ker (frobeniusDifferenceHom J d r),
      y ≫ GrpObj.kerι (frobeniusDifferenceHom J d r) = x := by
  let f := frobeniusDifferenceHom J d r
  have hx : x ≫ f = 1 := by
    change x ≫ (frobeniusEnd J d / (𝟙 J)^r) = 1
    rw [GrpObj.comp_div, GrpObj.comp_zpow, Category.comp_id, frobeniusEnd_point J d σ power x, eigen, div_self']
  exact ⟨GrpObj.kerLift f x hx, GrpObj.kerLift_kerι f x hx, fun y hy => GrpObj.kerLift_unique f x hx y hy⟩

end
end Fpt.MilneConstant.TateGraph
