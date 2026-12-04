import Fpt.References.MilneConstant.AlgebraicTateActions

/-! Division of actual morphisms of abelian varieties through multiplication.
In the two-primary case this can be detected on their geometric Tate lattices. -/
namespace Fpt.MilneConstant.TateGraph
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj AddCommGroup
open scoped Pointwise
universe u
noncomputable section
local notation "R" => ℤ_[2]
variable {k K : Type u} [Field k] [CharP k 3] [Field K] [Algebra k K] [IsAlgClosed K] [IsSepClosure k K]
variable {J E : Over (Spec (.of k))} [GrpObj J] [IsAbelianVariety J] [GrpObj E] [IsAbelianVariety E]
variable (f : J ⟶ E) [IsMonHom f]

omit [CharP k 3] [IsAbelianVariety E] in
/-- Pulling a homomorphism back on both sides by isogenies determines it.
On the target side it suffices to have a reverse map factoring [m]. This
gives uniqueness of a descended polarization homomorphism. -/
theorem hom_eq_of_isogeny_composites {X Y : Over (Spec (.of k))}
    (q : X ⟶ J) [Epi q] (p : E ⟶ Y) (v : Y ⟶ E) (m : ℕ) (hm : 0 < m)
    (factor : p ≫ v = (𝟙 E)^m) (g : J ⟶ E) [IsMonHom g]
    (equal : q ≫ f ≫ p = q ≫ g ≫ p) : f = g := by
  have mulJ := isIsogeny_npow_id (A := J) m hm
  have : Flat ((𝟙 J)^m).left := IsIsogeny.flat _
  have : Surjective ((𝟙 J)^m).left := surjective_npow_id J m hm
  have : Epi ((𝟙 J)^m).left := Flat.epi_of_flat_of_surjective _
  have : Epi ((𝟙 J)^m) := Over.epi_of_epi_left _
  have h := congrArg (fun w : J ⟶ Y => w ≫ v) ((cancel_epi q).mp equal)
  simp only [Category.assoc, factor, MonObj.comp_pow, Category.comp_id] at h
  apply (cancel_epi ((𝟙 J)^m)).mp
  simpa only [MonObj.pow_comp, Category.id_comp] using h

omit [CharP k 3] in
/-- A group morphism killing the represented (m)-torsion factors over the
ground field through multiplication by (m). -/
theorem divide_morphism_of_kills_torsion (m : ℕ) (hm : 0 < m)
    (kills : torsionSubgroupScheme.ι J m ≫ f=1) :
    ∃ (g : J ⟶ E) (_hg : IsMonHom g), ((𝟙 J)^m) ≫ g=f := by
  let q := (𝟙 J)^m
  have : IsIsogeny q := isIsogeny_npow_id m hm
  have : IsMonHom q := inferInstanceAs (IsMonHom ((𝟙 J)^m))
  have : IsFinite q.left := IsIsogeny.isFinite q
  have : Flat q.left := IsIsogeny.flat q
  obtain ⟨g,hg⟩ := exists_over_desc q f (by
    intro T x y e
    let c := x/y
    have hc : c ≫ q=toUnit T ≫ η[J] := by
      change (x/y) ≫ q=(1 : T ⟶ J)
      rw [GrpObj.div_comp,e,div_self']
    let t : T ⟶ torsionSubgroupScheme J m := GrpObj.kerLift q c hc
    have hi : t ≫ torsionSubgroupScheme.ι J m=c := GrpObj.kerLift_kerι q c hc
    apply div_eq_one.mp
    rw [←GrpObj.div_comp,←show c=x/y from rfl,←hi,Category.assoc,kills,MonObj.comp_one])
  have point : η[J] ≫ g=η[E] := by
    calc η[J] ≫ g=(η[J] ≫ q) ≫ g := congrArg (· ≫ g) (IsMonHom.one_hom q).symm
         _ = η[E] := by rw [Category.assoc,hg,IsMonHom.one_hom]
  exact ⟨g,isMonHom_of_pointed g point,hg⟩

omit [CharP k 3] in
theorem divide_morphism_of_kills_two (kills : torsionSubgroupScheme.ι J 2 ≫ f=1) :
    ∃ (g : J ⟶ E) (_hg : IsMonHom g), ((𝟙 J)^2) ≫ g=f :=
  divide_morphism_of_kills_torsion f 2 (by decide) kills

/-- In characteristic three the prime-to-three represented torsion is
annihilated as a scheme as soon as its geometric points are annihilated. -/
theorem kills_torsion_of_geometric (m : ℕ) (hm : 0 < m) (primeToThree : ¬ 3 ∣ m)
    (kills : ∀ x : GPoint (k := k) (K := K) ⟶ torsionSubgroupScheme J m,
      x ≫ torsionSubgroupScheme.ι J m ≫ f = 1) :
    torsionSubgroupScheme.ι J m ≫ f=1 := by
  let z := torsionSubgroupScheme.ι J m ≫ f
  have power : z ≫ (𝟙 E)^m=toUnit _ ≫ η[E] := by
    change (torsionSubgroupScheme.ι J m ≫ f) ≫ (𝟙 E)^m=1
    rw [MonObj.comp_pow,Category.comp_id,←MonObj.pow_comp,torsionSubgroupScheme.ι_pow,MonObj.one_comp]
  let l : torsionSubgroupScheme J m ⟶ torsionSubgroupScheme E m := GrpObj.kerLift ((𝟙 E)^m) z power
  have fl : l ≫ torsionSubgroupScheme.ι E m=z := GrpObj.kerLift_kerι _ _ _
  have : IsFiniteEtale (torsionSubgroupScheme J m).hom :=
    @IsFiniteEtale.mk _ _ _ (isFinite_torsionSubgroupScheme J m hm)
      (etale_torsionSubgroupScheme 3 J m hm primeToThree)
  have : IsFiniteEtale (torsionSubgroupScheme E m).hom :=
    @IsFiniteEtale.mk _ _ _ (isFinite_torsionSubgroupScheme E m hm)
      (etale_torsionSubgroupScheme 3 E m hm primeToThree)
  have el : l=1 := by
    apply finiteEtale_ext_points (K:=K)
    intro p
    apply (cancel_mono (torsionSubgroupScheme.ι E m)).mp
    rw [Category.assoc,fl,MonObj.comp_one,MonObj.one_comp]
    exact kills p
  change z=1
  rw [←fl,el,MonObj.one_comp]

/-- To kill the represented two-power torsion, it suffices to check
divisibility of each image vector on the geometric Tate lattice. -/
theorem kills_two_power_of_tate_image (n : ℕ)
    (image : LinearMap.range (tateModule.map (ℓ := 2) (onGeometricPoints f)) ≤
      (2:R)^n • (⊤ : Submodule R (T (Gp (K:=K) E)))) :
    torsionSubgroupScheme.ι J (2^n) ≫ f = 1 := by
  apply kills_torsion_of_geometric (K := K) f (2^n) (by positivity)
    (fun h => (by decide : ¬ 3 ∣ 2) ((Nat.prime_three.dvd_of_dvd_pow h)))
  intro x
  obtain ⟨t,rfl⟩ := atLevel_surjective J n x
  rw [← Category.assoc, atLevel_ι]
  let w := tateModule.map (ℓ := 2) (onGeometricPoints f) t
  have hw : w ∈ ((2:R)^n • (⊤ : Submodule R (T (Gp (K:=K) E)))).toAddSubgroup :=
    image ⟨t,rfl⟩
  have hker := tateModule.ker_toTorsionBy (ℓ := 2) (M := Gp (K:=K) E) n
  simp only [Nat.cast_ofNat] at hker
  rw [← hker, AddMonoidHom.mem_ker] at hw
  exact congrArg Additive.toMul (congrArg Subtype.val hw)

/-- If the action on the integral Tate lattice is twice a linear map, it
kills the finite étale two-torsion scheme. -/
theorem kills_two_of_divisible_tate (u : T (Gp (K:=K) J) →ₗ[R] T (Gp (K:=K) E))
    (even : tateModule.map (onGeometricPoints f)=(2:R) • u) :
    torsionSubgroupScheme.ι J 2 ≫ f=1 := by
  apply kills_torsion_of_geometric (K := K) f 2 (by decide) (by decide)
  intro p
  obtain ⟨t,rfl⟩ := atLevel_surjective J 1 p
  change atLevel J 1 t ≫ torsionSubgroupScheme.ι J (2^1) ≫ f=1
  rw [←Category.assoc,atLevel_ι]
  have eval := congrArg (fun w : T (Gp (K:=K) J) →ₗ[R] T (Gp (K:=K) E) => (w t).1 1) even
  have zero : ((2:R) • (u t)).1 1=0 := by
    rw [two_smul]
    change (u t).1 1+(u t).1 1=0
    simpa only [pow_one,Int.ofNat_eq_natCast,natCast_zsmul,two_smul] using
      tateModule.pow_zsmul_coe (u t) 1
  exact congrArg Additive.toMul (eval.trans zero)

theorem divide_morphism_of_divisible_tate (u : T (Gp (K:=K) J) →ₗ[R] T (Gp (K:=K) E))
    (even : tateModule.map (onGeometricPoints f)=(2:R) • u) :
    ∃ (g : J ⟶ E) (_hg : IsMonHom g), ((𝟙 J)^2) ≫ g=f ∧ tateModule.map (onGeometricPoints g)=u := by
  obtain ⟨g,hg,factor⟩ := divide_morphism_of_kills_two f (kills_two_of_divisible_tate f u even)
  refine ⟨g,hg,factor,?_⟩
  apply LinearMap.ext
  intro t
  apply sub_eq_zero.mp
  apply tateModule.eq_zero_of_pow_zsmul_eq_zero (k:=1)
  rw [pow_one,smul_sub,sub_eq_zero]
  have eq := congrArg (fun w : T (Gp (K:=K) J) →ₗ[R] T (Gp (K:=K) E) => w t) even
  change (2:ℤ) • tateModule.map (onGeometricPoints g) t=(2:ℤ) • u t
  rw [two_smul,two_smul]
  rw [LinearMap.smul_apply,two_smul] at eq
  rw [←eq]
  apply Subtype.ext; funext n
  apply Additive.toMul.injective
  change (t.1 n).toMul ≫ g * (t.1 n).toMul ≫ g=(t.1 n).toMul ≫ f
  rw [←factor,←Category.assoc,MonObj.comp_pow,Category.comp_id,MonObj.pow_comp,pow_two]

end
end Fpt.MilneConstant.TateGraph
