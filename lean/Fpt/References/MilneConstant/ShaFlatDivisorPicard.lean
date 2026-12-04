import Fpt.References.MilneConstant.ShaFlatDivisorOrder

/-! Pullback of a divided Kummer divisor and its line bundle along a
finite flat morphism of smooth proper geometric curves. -/
namespace Fpt.MilneConstant.ShaExt
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
open scoped AlgebraicGeometry.Scheme.Modules
noncomputable section
universe u
variable {k : Type u} [Field k] [IsAlgClosed k]
  {C X : Scheme.{u}} [C.Over (Spec (.of k))] [X.Over (Spec (.of k))]
  [IsIntegral C] [IsIntegral X] [IsNoetherian C] [IsNoetherian X]
  [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
  (q : C ⟶ X) [IsFinite q] [Flat q]

include k in
/-- The pulled-back ideal is generated near P by the pullback of a
generator at its image, so its order acquires the ramification index. -/
theorem flat_ordAt_comap {I : X.IdealSheafData} (hI : I.IsInvertible) (P : closedPoints C) :
    (I.comap q).ordAt P.val = I.ordAt (q P.val) * q.divisorRamificationIndex P.val := by
  obtain ⟨U,hu,b,hb⟩ := hI.isLocallyPrincipal (q P.val)
  let V : C.affineOpens := ⟨q ⁻¹ᵁ U.val,U.property.preimage q⟩
  have hv : P.val ∈ V.val := hu
  have : Nonempty U.val := ⟨⟨q P.val,hu⟩⟩
  have : Nonempty V.val := ⟨⟨P.val,hv⟩⟩
  have hq : (I.comap q).ideal V = Ideal.span {(q.app U.val) b} := by
    rw [I.ideal_comap_appLE q U V le_rfl,hb,Ideal.map_span,Set.image_singleton]
    rw [← Scheme.Hom.app_eq_appLE]
  let H := (q.divisorFunctionFieldMap q.divisor_genericPoint_of_flat).hom
  have hg : H (X.germToFunctionField U.val b) = C.germToFunctionField V.val ((q.app U.val) b) := by
    rw [← algebraMap_germ_eq_germToFunctionField _ hu, ← algebraMap_germ_eq_germToFunctionField _ hv,
      flat_divisorFunctionFieldMap_stalk,Scheme.Hom.germ_stalkMap_apply]
  rw [(I.comap q).ordAt_eq hv hq,I.ordAt_eq hu hb,← hg]
  exact flat_pullback_ord (k:=k) q P (Units.mk0 _ (hI.germToFunctionField_ne_zero hb))

/-- Divisors defined by invertible ideals commute with scheme pullback in
the Picard group. -/
private theorem flat_ideal_toPic {I : X.IdealSheafData} (hI : I.IsInvertible) (D : X.Divisor)
    (order : ∀ P : closedPoints X, D P = I.ordAt P.val) :
    (Pic.mapHom q).toAdditive (Divisor.toPic k X D) =
      Divisor.toPic k C (Divisor.flatPullback q D) := by
  have hJ := hI.comap_of_flat q
  have := hI.isInvertible_dual_toModules
  have := hJ.isInvertible_dual_toModules
  obtain ⟨DX,hx,hpic⟩ := hI.toMul_toPic_eq (k:=k)
  have eqX : DX = D := Finsupp.ext (fun P => (hx P).trans (order P).symm)
  obtain ⟨DC,hc,hcPic⟩ := hJ.toMul_toPic_eq (k:=k)
  have eqC : DC = Divisor.flatPullback q D := by
    ext P
    rw [hc,flat_ordAt_comap (k:=k) q hI,Divisor.flatPullback_apply,order]
  subst DX
  rw [← eqC]
  apply Additive.toMul.injective
  change Pic.mapHom q (Divisor.toPic k X D).toMul = (Divisor.toPic k C DC).toMul
  rw [hpic,hcPic]
  obtain ⟨e⟩ := hI.nonempty_pullback_dual_toModules_iso q hJ
  exact Pic.eq_iff_nonempty_iso.2 ⟨fromSkeletonToSkeletonIso _ ≪≫
    (Scheme.Modules.pullback q).mapIso (Pic.ofIsInvertibleIso _) ≪≫ e ≪≫ (Pic.ofIsInvertibleIso _).symm⟩

/-- Pullback of an arbitrary integral divisor agrees with pullback of its line bundle. -/
theorem flat_pullback_toPic (D : X.Divisor) :
    (Pic.mapHom q).toAdditive (Divisor.toPic k X D) =
      Divisor.toPic k C (Divisor.flatPullback q D) := by
  classical
  induction D using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add D E hD hE => simp only [map_add,hD,hE]
  | single P n =>
    let I := IdealSheafData.vanishingIdeal (X:=X) ⟨{P.val},P.property⟩
    have hI : I.IsInvertible := isInvertible_vanishingIdeal_of_smoothOfRelativeDimension_one (X ↘ Spec (.of k)) P.property
    have h (x : closedPoints X) : (Finsupp.single P (1:ℤ)) x = I.ordAt x.val := by
      by_cases hx : P=x
      · subst x
        rw [Finsupp.single_eq_same]
        exact (ordAt_vanishingIdeal_self (X ↘ Spec (.of k)) P.property).symm
      · rw [Finsupp.single_eq_of_ne (Ne.symm hx)]
        exact (ordAt_vanishingIdeal_of_ne P.property (fun e => hx (Subtype.ext e.symm))).symm
    have p := flat_ideal_toPic (k:=k) q hI _ h
    have s : Finsupp.single P n = n • Finsupp.single P (1:ℤ) := by simp
    rw [s,map_zsmul,map_zsmul,map_zsmul,map_zsmul,p]

variable [IsCurve (C ↘ Spec (.of k))] [IsCurve (X ↘ Spec (.of k))]
  [IsProper (C ↘ Spec (.of k))] [IsProper (X ↘ Spec (.of k))]

/-- Naturality of the unramified Kummer–Picard correspondence on actual units. -/
theorem flat_pullback_Kummer_picard (m : ℕ) (hm : (m:k) ≠ 0)
    (f : DivisorClasses.divisibleDivisor X.div m) (g : DivisorClasses.divisibleDivisor C.div m)
    (rel : g.1 = Additive.ofMul
      (Units.map (q.divisorFunctionFieldMap q.divisor_genericPoint_of_flat).hom.toMonoidHom f.1.toMul)) :
    (Pic.mapHom q).toAdditive
        ((geometricUnramifiedPowersEquivPic X m hm) (QuotientAddGroup.mk' _ f)).1 =
      ((geometricUnramifiedPowersEquivPic C m hm) (QuotientAddGroup.mk' _ g)).1 := by
  obtain ⟨D,hd⟩ := (DivisorClasses.mem_divisibleDivisor X.div m f.1).1 f.2
  have hg : m • Divisor.flatPullback q D = C.div g.1 := by
    rw [← map_nsmul,hd,flat_pullback_principal (k:=k),rel]
  rw [geometricKummerPic_divisor X m hm f D hd,geometricKummerPic_divisor C m hm g _ hg,flat_pullback_toPic]

/-- Pullback preserves divisibility of the principal divisor. -/
def flatPullbackDivisible (m : ℕ) :
    DivisorClasses.divisibleDivisor X.div m →+ DivisorClasses.divisibleDivisor C.div m := by
  let j := (Units.map (q.divisorFunctionFieldMap q.divisor_genericPoint_of_flat).hom.toMonoidHom).toAdditive
  refine (j.comp (DivisorClasses.divisibleDivisor X.div m).subtype).codRestrict _ (fun f => ?_)
  obtain ⟨D,hd⟩ := (DivisorClasses.mem_divisibleDivisor X.div m f.1).mp f.2
  exact (DivisorClasses.mem_divisibleDivisor C.div m _).2
    ⟨Divisor.flatPullback q D, (map_nsmul (Divisor.flatPullback q) m D).symm.trans <|
      (congrArg (Divisor.flatPullback q) hd).trans (flat_pullback_principal (k:=k) q f.1)⟩

/-- The homomorphism on unramified power classes induced by the actual
map of function fields. -/
def flatPullbackUnramifiedPowers (m : ℕ) : geometricUnramifiedPowers X m →+ geometricUnramifiedPowers C m :=
  QuotientAddGroup.map _ _ (flatPullbackDivisible (k:=k) q m) (by
    rintro _ ⟨a,rfl⟩
    let j := (Units.map (q.divisorFunctionFieldMap q.divisor_genericPoint_of_flat).hom.toMonoidHom).toAdditive
    exact ⟨j a,Subtype.ext (map_nsmul j m a).symm⟩)

/-- Pullback on unramified power classes commutes with the Picard
identification over the entire quotient. -/
theorem flatPullbackUnramifiedPowers_picard (m : ℕ) (hm : (m:k) ≠ 0) (a : geometricUnramifiedPowers X m) :
    (Pic.mapHom q).toAdditive ((geometricUnramifiedPowersEquivPic X m hm) a).1 =
      ((geometricUnramifiedPowersEquivPic C m hm) (flatPullbackUnramifiedPowers (k:=k) q m a)).1 := by
  induction a using QuotientAddGroup.induction_on with
  | _ f => exact flat_pullback_Kummer_picard q m hm f (flatPullbackDivisible (k:=k) q m f) rfl

end
end Fpt.MilneConstant.ShaExt
