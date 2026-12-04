import Fpt.References.MilneConstant.ArithmeticTateProduct
import Fpt.References.MilneConstant.ExteriorPolarization
import Fpt.References.MilneConstant.TateThetaBaseChangeSymmetry
import Fpt.References.MilneConstant.TateThetaLevelImage
import Fpt.References.MilneConstant.ThetaPairingIsoInvariant
import Fpt.References.MilneConstant.ThetaRationalProduct

/-! The rational theta form of the ground-field product polarization, in Galois-equivariant coordinates. -/
namespace Fpt.MilneConstant.TateGraph

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory MonObj Scheme.Modules AddCommGroup
open scoped TensorProduct

noncomputable section
set_option quotPrecheck false
universe u

local notation "R" => ℤ_[2]
local notation "Q" => ℚ_[2]

variable {k K : Type u} [Field k] [CharP k 3] [Field K] [CharP K 3] [Algebra k K]
  [IsAlgClosed K] [IsSepClosure k K]

local notation "β" => Spec.map (CommRingCat.ofHom (algebraMap k K))
local notation "S" => 𝟙_ (Over (Spec (.of K)))
local notation "V(" X ")" => (Q ⊗[R] T (Gp (K := K) X))
local notation "G(" X ")" => geometricConstantBaseChange (K := K) X
local notation "W(" X ")" => (Q ⊗[R] T (Additive (S ⟶ G(X))))

/-- Passage from geometric Tate points to Tate sections after extension of the ground field. -/
def rationalGeometricSections (A : Over (Spec (.of k))) [GrpObj A] [IsAbelianVariety A] :
    V(A) ≃ₗ[Q] W(A) :=
  (tateModule.congr (ℓ := 2) (geometricSections (K := K) A)).baseChange R Q _ _

omit [CharP k 3] [CharP K 3] [IsAlgClosed K] [IsSepClosure k K] in
theorem rationalGeometricSections_natural {A B : Over (Spec (.of k))}
    [GrpObj A] [GrpObj B] [IsAbelianVariety A] [IsAbelianVariety B]
    (f : A ⟶ B) [IsMonHom f] (x : V(A)) :
    rationalGeometricSections B (rationalGeometricPointMap f x) =
      (tateModule.map (thetaSectionMap ((Over.pullback β).map f))).baseChange Q
        (rationalGeometricSections A x) := by
  obtain ⟨n,t,rfl⟩ := rationalTateModule.exists_eq_inv_pow_tmul x
  simp only [rationalGeometricSections, rationalGeometricPointMap, LinearMap.baseChange_tmul,
    LinearEquiv.baseChange_tmul]
  congr 1
  apply Subtype.ext
  funext j
  apply Additive.toMul.injective
  exact geometricSections_natural f (t.val j)

private theorem scalarTateForm_precompose {G H : Type u} [AddCommGroup G] [AddCommGroup H]
    (e : T G ≃ₗ[R] T H) (b : T H →ₗ[R] T H →ₗ[R] T (Additive Kˣ))
    (x y : Q ⊗[R] T G) :
    scalarTateForm ((b.compl₂ e.toLinearMap).comp e.toLinearMap) x y =
      scalarTateForm b (e.baseChange R Q _ _ x) (e.baseChange R Q _ _ y) := by
  obtain ⟨n,s,rfl⟩ := rationalTateModule.exists_eq_inv_pow_tmul x
  obtain ⟨m,t,rfl⟩ := rationalTateModule.exists_eq_inv_pow_tmul y
  simp only [scalarTateForm, LinearMap.BilinForm.baseChange_tmul, LinearMap.compr₂_apply,
    LinearEquiv.baseChange_tmul, LinearMap.compl₂_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe]

omit [CharP k 3] [IsSepClosure k K] in
theorem scalarGeometricThetaPairing_sections (A : Over (Spec (.of k))) [GrpObj A]
    [IsAbelianVariety A] (L : (G(A)).left.Modules) [L.IsInvertible]
    (h : Nonempty (overPullback ι[G(A)] L ≅ L)) (x y : V(A)) :
    scalarTateForm (geometricThetaPairing A L h) x y =
      scalarTateForm (thetaTatePairing (G(A)) L h)
        (rationalGeometricSections A x) (rationalGeometricSections A y) :=
  scalarTateForm_precompose (tateModule.congr (ℓ := 2) (geometricSections (K := K) A)) _ x y

private def geometricPullbackCompIso {A B : Over (Spec (.of k))}
    (f : A ⟶ B) (L : B.left.Modules) :
    (Scheme.Modules.pullback (pullback.fst A.hom β)).obj (overPullback f L) ≅
      overPullback ((Over.pullback β).map f)
        ((Scheme.Modules.pullback (pullback.fst B.hom β)).obj L) :=
  let p := pullback.fst A.hom β
  let q := pullback.fst B.hom β
  let g := ((Over.pullback β).map f).left
  have h : g ≫ q = p ≫ f.left := pullback.lift_fst _ _ _
  (pullbackComp p f.left).app L ≪≫ (pullbackCongr h.symm).app L ≪≫
    (pullbackComp g q).symm.app L

variable (A : Over (Spec (.of k))) [GrpObj A] [IsAbelianVariety A]
variable (L : A.left.Modules)
local instance abelianForThetaProduct : IsAbelianVariety (A ⊗ A) := product_abelian A A

/-- The exterior square of the polarization line bundle over the ground field. -/
def productPolarization : (A ⊗ A).left.Modules :=
  overPullback (fst A A) L ⊗ overPullback (snd A A) L

omit [CharP k 3] [IsAbelianVariety A] in
/-- A symmetric polarization stays symmetric on the ground-field square. -/
theorem productPolarization_symmetric (h : Nonempty (overPullback ι[A] L ≅ L)) :
    Nonempty (overPullback ι[A ⊗ A] (productPolarization A L) ≅ productPolarization A L) :=
  exterior_symmetric (fst A A) (snd A A) L L h h

omit [CharP k 3] [GrpObj A] [IsAbelianVariety A] in
/-- An ample polarization stays ample on the ground-field square. -/
theorem productPolarization_ample (h : AlgebraicGeometry.IsAmple A.hom L) :
    AlgebraicGeometry.IsAmple (A ⊗ A).hom (productPolarization A L) :=
  exterior_square_ample A.hom L h

local notation "p" => pullback.fst A.hom β
local notation "p₂" => pullback.fst (A ⊗ A).hom β
local notation "Lₖ" => (Scheme.Modules.pullback p).obj L
local notation "Pₖ" => (Scheme.Modules.pullback p₂).obj (productPolarization A L)
local notation "fₖ" => (Over.pullback β).map (fst A A)
local notation "gₖ" => (Over.pullback β).map (snd A A)

/-- Base change of the exterior square is the exterior square along the base-changed projections. -/
def geometricProductPolarizationIso :
    Pₖ ≅ overPullback fₖ Lₖ ⊗ overPullback gₖ Lₖ :=
  (nonempty_pullback_tensorObj_iso p₂ _ _).some ≪≫
    (geometricPullbackCompIso (K := K) (fst A A) L ⊗ᵢ
      geometricPullbackCompIso (K := K) (snd A A) L)

variable [L.IsInvertible]

instance productPolarization_isInvertible : (productPolarization A L).IsInvertible := by
  unfold productPolarization
  infer_instance

variable (h : Nonempty (overPullback ι[A] L ≅ L))
local notation "hₖ" => nonempty_iso_inv_geometricBaseChange (K := K) A L h
local notation "h₂" => nonempty_iso_inv_geometricBaseChange (K := K) (A ⊗ A)
  (productPolarization A L) (productPolarization_symmetric A L h)

private theorem scalarExteriorForm_of_iso {X Y Z : Over (Spec (.of K))}
    [GrpObj X] [GrpObj Y] [GrpObj Z]
    [IsAbelianVariety X] [IsAbelianVariety Y] [IsAbelianVariety Z]
    (f : X ⟶ Y) (g : X ⟶ Z) [IsMonHom f] [IsMonHom g]
    (M : X.left.Modules) (N : Y.left.Modules) (P : Z.left.Modules)
    [M.IsInvertible] [N.IsInvertible] [P.IsInvertible]
    (e : M ≅ overPullback f N ⊗ overPullback g P)
    (hm : Nonempty (overPullback ι[X] M ≅ M)) (hn : Nonempty (overPullback ι[Y] N ≅ N))
    (hp : Nonempty (overPullback ι[Z] P ≅ P)) (x y : Q ⊗[R] T (Additive (S ⟶ X))) :
    scalarTateForm (thetaTatePairing X M hm) x y =
      scalarTateForm (thetaTatePairing Y N hn)
        ((tateModule.map (thetaSectionMap f)).baseChange Q x)
        ((tateModule.map (thetaSectionMap f)).baseChange Q y) +
      scalarTateForm (thetaTatePairing Z P hp)
        ((tateModule.map (thetaSectionMap g)).baseChange Q x)
        ((tateModule.map (thetaSectionMap g)).baseChange Q y) := by
  have he : thetaTatePairing X M hm =
      thetaTatePairing X (overPullback f N ⊗ overPullback g P)
        (exterior_symmetric f g N P hn hp) := by
    apply LinearMap.ext
    intro s
    apply LinearMap.ext
    intro t
    exact (thetaTatePairing_iso e hm (exterior_symmetric f g N P hn hp) s t).symm
  rw [he]
  exact scalarThetaForm_product f g N P hn hp x y

private theorem compareProductForms {V W V' W' : Type u}
    (e : V → W × W) (s : V → V') (t : W → W')
    (f g : V' → W')
    (b : V → V → Q) (c : W → W → Q)
    (b' : V' → V' → Q) (c' : W' → W' → Q)
    (hb : ∀ x y, b x y = b' (s x) (s y))
    (hc : ∀ x y, c x y = c' (t x) (t y))
    (hprod : ∀ x y, b' x y = c' (f x) (f y) + c' (g x) (g y))
    (hf : ∀ x, f (s x) = t (e x).1)
    (hg : ∀ x, g (s x) = t (e x).2)
    (x y : V) :
    b x y = c (e x).1 (e y).1 + c (e x).2 (e y).2 := by
  rw [hb, hprod, hf, hf, hg, hg, hc, hc]

private theorem scalarExteriorForm_coords {X Y : Over (Spec (.of K))}
    [GrpObj X] [GrpObj Y] [IsAbelianVariety X] [IsAbelianVariety Y]
    (f g : X ⟶ Y) [IsMonHom f] [IsMonHom g]
    (M : X.left.Modules) (N : Y.left.Modules) [M.IsInvertible] [N.IsInvertible]
    (iso : M ≅ overPullback f N ⊗ overPullback g N)
    (hm : Nonempty (overPullback ι[X] M ≅ M)) (hn : Nonempty (overPullback ι[Y] N ≅ N))
    {V W : Type u} (e : V → W × W)
    (s : V → Q ⊗[R] T (Additive (S ⟶ X))) (t : W → Q ⊗[R] T (Additive (S ⟶ Y)))
    (b : V → V → Q) (c : W → W → Q)
    (hb : ∀ x y, b x y = scalarTateForm (thetaTatePairing X M hm) (s x) (s y))
    (hc : ∀ x y, c x y = scalarTateForm (thetaTatePairing Y N hn) (t x) (t y))
    (hf : ∀ x, (tateModule.map (thetaSectionMap f)).baseChange Q (s x) = t (e x).1)
    (hg : ∀ x, (tateModule.map (thetaSectionMap g)).baseChange Q (s x) = t (e x).2)
    (x y : V) :
    b x y = c (e x).1 (e y).1 + c (e x).2 (e y).2 :=
  compareProductForms e s t
    (fun x => (tateModule.map (thetaSectionMap f)).baseChange Q x)
    (fun x => (tateModule.map (thetaSectionMap g)).baseChange Q x) b c
    (fun x y => scalarTateForm (thetaTatePairing X M hm) x y)
    (fun x y => scalarTateForm (thetaTatePairing Y N hn) x y) hb hc
    (scalarExteriorForm_of_iso f g M N N iso hm hn hn) hf hg x y

set_option maxHeartbeats 500000 in
set_option linter.defProp false in
/-- The theta form of the actual ground-field exterior polarization is the sum of the two
factor forms in the original rational Tate coordinates. -/
def scalarGeometricThetaPairing_product (x y : V(A ⊗ A)) :=
  let e := rationalProductTateEquiv (K := K) (A := A) (B := A)
  let s := rationalGeometricSections (K := K) (A ⊗ A)
  let t := rationalGeometricSections (K := K) A
  have hf (z : V(A ⊗ A)) :=
    (rationalGeometricSections_natural (fst A A) z).symm.trans
      (congrArg (rationalGeometricSections A) (rationalProductTateEquiv_fst z).symm)
  have hg (z : V(A ⊗ A)) :=
    (rationalGeometricSections_natural (snd A A) z).symm.trans
      (congrArg (rationalGeometricSections A) (rationalProductTateEquiv_snd z).symm)
  let b := scalarTateForm (geometricThetaPairing (A ⊗ A) Pₖ h₂)
  let c := scalarTateForm (geometricThetaPairing A Lₖ hₖ)
  scalarExteriorForm_coords (K := K) (X := G(A ⊗ A)) (Y := G(A)) fₖ gₖ Pₖ Lₖ
    (geometricProductPolarizationIso (K := K) A L) h₂ hₖ
    e s t (fun x y => b x y) (fun x y => c x y)
    (fun u v => scalarGeometricThetaPairing_sections (K := K) (A ⊗ A) Pₖ h₂ u v)
    (fun u v => scalarGeometricThetaPairing_sections (K := K) A Lₖ hₖ u v)
    hf hg x y

end
end Fpt.MilneConstant.TateGraph
