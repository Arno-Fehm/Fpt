import Fpt.Section03.CharThree.GoodResidueOrder

/-! At a unit parameter the cubic resolvent has derivative -a. Its rational
roots lift uniquely from the residue field by Hensel's lemma. -/
namespace Fpt.CharThree
noncomputable section
open Fpt.CompletedPlace Polynomial IsLocalRing
attribute [local instance] Classical.decEq
variable {k : Type} [Field k] [CharP k 3] (P : Place k)
local notation "K" => FieldAt P
local notation "O" => integers K
local notation "κ" => ResidueField O

private theorem cubic_rootSet_iff {F : Type} [Field F] (a x : F) :
    x∈(cubicResolvent a).rootSet F ↔ x^3=a*(x+1) := by
  rw [rootSet_cubic_iff,cubicResolvent_isRoot]
  rfl

private def integralCubic (a : O) := {x : O // x^3=a*(x+1)}

private def integralCubicEquiv (a : O) : integralCubic P a ≃ (cubicResolvent (a:K)).rootSet K := by
  let f (x : integralCubic P a) : (cubicResolvent (a:K)).rootSet K :=
    ⟨x.val,(cubic_rootSet_iff ..).mpr (congrArg ((integers K).subtype) x.property)⟩
  apply Equiv.ofBijective f
  constructor
  · intro x y h
    exact Subtype.ext (Subtype.ext (congrArg (fun z : (cubicResolvent (a:K)).rootSet K => z.val) h))
  · rintro ⟨x,hx⟩
    have he := (cubic_rootSet_iff ..).mp hx
    have hi : IsIntegral O x := ⟨cubicResolvent a,cubicResolvent_monic _,by
      change (cubicResolvent a).eval₂ (algebraMap O K) x=0
      simp only [cubicResolvent,eval₂_add,eval₂_pow,eval₂_X,eval₂_neg,eval₂_C,eval₂_mul,map_neg]
      change x^3+(- (a:K)*x + -(a:K))=0
      linear_combination he⟩
    obtain ⟨y,hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
    have hy' : (y:K)=x := hy
    have hY : y^3=a*(y+1) := by
      apply Subtype.ext
      change (y:K)^3=(a:K)*((y:K)+1)
      rwa [hy']
    exact ⟨⟨y,hY⟩,Subtype.ext hy'⟩

/-- Reduction induces a bijection on the roots of the unramified cubic. -/
def cubicRootReduction (a : O) (ha : Valued.v (a:K)=1) :
    (cubicResolvent (a:K)).rootSet K ≃ (cubicResolvent ((residue O) a)).rootSet κ := by
  let : CharP K 3 := ((inclusion P).charP_iff_charP 3).mp inferInstance
  let ρ := residue O
  let v : Valuation K Γ := Valued.v
  let f (x : integralCubic P a) : (cubicResolvent (ρ a)).rootSet κ := ⟨ρ x.val,(cubic_rootSet_iff ..).mpr (by
    simpa only [map_pow,map_mul,map_add,map_one] using congrArg ρ x.property)⟩
  apply (integralCubicEquiv P a).symm.trans (Equiv.ofBijective f ?_)
  constructor
  · intro x y h
    have hv : v ((x.val:K)-(y.val:K))<1 := (residue_zero_iff (x.val-y.val)).mp
      (by rw [map_sub]; exact sub_eq_zero.mpr (congrArg Subtype.val h))
    have hx : (x.val:K)^3=(a:K)*((x.val:K)+1) := congrArg ((integers K).subtype) x.property
    have hy : (y.val:K)^3=(a:K)*((y.val:K)+1) := congrArg ((integers K).subtype) y.property
    apply Subtype.ext
    apply Subtype.ext
    by_contra ne
    have de : (x.val:K)-(y.val:K)≠0 := sub_ne_zero.mpr ne
    have eq : ((x.val:K)-(y.val:K))^2=(a:K) := by
      apply mul_left_cancel₀ de
      linear_combination hx-hy+((x.val:K)*(y.val:K)*((y.val:K)-(x.val:K)))*(CharP.cast_eq_zero K 3)
    have hpow : (v ((x.val:K)-(y.val:K)))^2=1 := by rw [←map_pow,eq,ha]
    exact (ne_of_lt (pow_lt_one₀ zero_le hv (by decide : 2≠0))) hpow
  · rintro ⟨x,hx⟩
    obtain ⟨r,hr⟩ := IsLocalRing.residue_surjective (R:=O) x
    change ρ r=x at hr
    have hr' := (cubic_rootSet_iff ..).mp hx
    let H := cubicResolvent a
    have sm : v ((H.eval r:O):K)<1 := (residue_zero_iff _).mp (by
      change ρ (H.eval r)=0
      simp only [H,cubicResolvent,eval_add,eval_pow,eval_X,eval_mul,eval_neg,eval_C,map_add,map_mul,map_pow,map_neg,hr]
      linear_combination hr')
    have der : v ((H.derivative.eval r:O):K)=1 := by
      have h3 : (3:O)=0 := Subtype.ext (CharP.cast_eq_zero K 3)
      have hd : H.derivative=C (3:O)*X^2+C (-a) := by
        simp only [H,cubicResolvent,derivative_add,derivative_X_pow,derivative_mul,derivative_C,derivative_X,
          zero_mul,zero_add,mul_one,add_zero]
        rfl
      rw [hd,h3]
      simp only [map_zero,zero_mul,zero_add,eval_C]
      change v (-(a:K))=1
      rwa [v.map_neg]
    obtain ⟨z,hz,near⟩ := hensel K (uniformizer P) H (cubicResolvent_monic a) r sm der
    refine ⟨⟨z,(cubicResolvent_isRoot a z).mp hz⟩,Subtype.ext ?_⟩
    change ρ z=x
    rw [←hr,←sub_eq_zero,←map_sub]
    exact (residue_zero_iff _).mpr near

end
end Fpt.CharThree
