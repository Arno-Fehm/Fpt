import Fpt.References.BrauerReciprocity.LocalInfinity
import Fpt.References.BrauerReciprocity.LocalNorm
import Fpt.References.BrauerReciprocity.TameFactorization

/-! At infinity the unit factor of a monic polynomial is congruent to one;
the angular part of a constant is its own residue. -/
namespace Fpt.BrauerReciprocity
open Fpt.CompletedPlace Fpt.MilneLocalEuler Polynomial IsLocalRing
noncomputable section
attribute [local instance] Classical.decEq
set_option maxHeartbeats 1500000
variable {k : Type} [Field k]
local notation "P" => (none : Place k)
local notation "K" => FieldAt (none : Place k)
local notation "O" => integers (FieldAt (none : Place k))
local notation "v" => (Valued.v : Valuation (FieldAt (none : Place k)) Γ)

def infinityUniformizer (k : Type) [Field k] : (FieldAt (none : Place k))ˣ :=
  Units.mk0 (inclusion (none : Place k) ((RatFunc.X : RatFunc k)⁻¹))
    ((_root_.map_ne_zero _).mpr (inv_ne_zero RatFunc.X_ne_zero))

theorem infinityUniformizer_value : v (infinityUniformizer k : K) = WithZero.exp (-1:ℤ) := by
  change v (inclusion P (RatFunc.X)⁻¹) = _
  rw [value_inclusion]
  change RatFunc.inftyValuation k (RatFunc.X)⁻¹ = _
  simpa only [one_div] using RatFunc.inftyValuation.X_inv k

private def angularField (p : k[X]) : RatFunc k :=
  algebraMap k[X] (RatFunc k) p / algebraMap k[X] (RatFunc k) (X^p.natDegree)

private theorem angular_small (p : k[X]) (hm : p.Monic) :
    v (inclusion P (angularField p)-1) < 1 := by
  let den := (X^p.natDegree : k[X])
  have hd : den ≠ 0 := pow_ne_zero _ X_ne_zero
  have hd' := RatFunc.algebraMap_ne_zero hd
  change v (inclusion P (angularField p)-1) < 1
  rw [← (inclusion P).map_one, ← map_sub,value_inclusion]
  change RatFunc.inftyValuation k (algebraMap k[X] (RatFunc k) p / algebraMap k[X] (RatFunc k) den - 1) < 1
  rw [div_sub_one hd',← map_sub]
  have er : p-den=p.eraseLead := by
    simpa [den,hm.leadingCoeff,← C_mul_X_pow_eq_monomial] using p.self_sub_monomial_natDegree_leadingCoeff
  rw [er]
  by_cases hz : p.eraseLead=0
  · simp [hz]
  have pos : 0 < RatFunc.inftyValuation k (algebraMap k[X] (RatFunc k) den) :=
    zero_lt_iff.mpr ((_root_.map_ne_zero _).mpr hd')
  rw [Valuation.map_div,div_lt_one₀ pos,RatFunc.inftyValuation_apply,
    RatFunc.inftyValuation.polynomial _ hz,RatFunc.inftyValuation_apply,
    RatFunc.inftyValuation.polynomial _ hd,WithZero.exp_lt_exp]
  simpa only [den,natDegree_X_pow,Int.ofNat_lt] using p.eraseLead_natDegree_lt_or_eraseLead_eq_zero.resolve_right hz

private theorem angular_value (p : k[X]) (hm : p.Monic) : v (inclusion P (angularField p))=1 := by
  have h := angular_small p hm
  have eq := (v).map_add_of_distinct_val (x:=inclusion P (angularField p)-1) (y:=1)
    (by simpa only [map_one] using h.ne)
  simpa only [sub_add_cancel,map_one,max_eq_right h.le] using eq

private def angularInteger (p : k[X]) (hm : p.Monic) : O :=
  ⟨inclusion P (angularField p),(angular_value p hm).le⟩

def infinityPrimeAngular (p : k[X]) (hm : p.Monic) : Oˣ :=
  ((Valuation.integer.integers v).isUnit_of_one' (x := angularInteger p hm) (angular_value p hm)).unit

theorem infinityPrimeAngular_value (p : k[X]) (hm : p.Monic) :
    (fieldUnit v (infinityPrimeAngular p hm) : K) = inclusion P (angularField p) :=
  congrArg Subtype.val ((Valuation.integer.integers v).isUnit_of_one' (x := angularInteger p hm) (angular_value p hm)).unit_spec

@[simp] theorem infinityPrimeAngular_residue (p : k[X]) (hm : p.Monic) :
    residueUnit v (infinityPrimeAngular p hm) = 1 := by
  apply Units.ext
  change residue O (infinityPrimeAngular p hm : O) = 1
  apply sub_eq_zero.mp
  rw [← (residue O).map_one, ← map_sub, residue_zero_iff_value_lt_one]
  change v ((fieldUnit v (infinityPrimeAngular p hm) : K)-1) < 1
  rw [infinityPrimeAngular_value]
  exact angular_small p hm

theorem infinityPrime_decomposition (p : ClosedPoint k) :
    Units.map (inclusion P).toMonoidHom (primeUnit p) =
      fieldUnit v (infinityPrimeAngular p.val p.property.2) * infinityUniformizer k ^ (-(p.val.natDegree : ℤ)) := by
  apply Units.ext
  rw [Units.val_mul,Units.val_zpow_eq_zpow_val,infinityPrimeAngular_value]
  change inclusion P (algebraMap k[X] (RatFunc k) p.val) =
    inclusion P (angularField p.val) * inclusion P (RatFunc.X)⁻¹ ^ (-(p.val.natDegree : ℤ))
  rw [← map_zpow₀,← map_mul]
  apply congrArg
  simp only [angularField,map_pow,RatFunc.algebraMap_X,zpow_neg,zpow_natCast,inv_pow,inv_inv]
  exact (div_mul_cancel₀ _ (pow_ne_zero p.val.natDegree (show (RatFunc.X : RatFunc k) ≠ 0 from RatFunc.X_ne_zero))).symm

def infinityConstantAngular (a : kˣ) : Oˣ := Units.map (infinityConstantInteger k) a

@[simp] theorem infinityConstantAngular_residue (a : kˣ) :
    residueUnit v (infinityConstantAngular a) = Units.map (infinityResidueEquiv k).toMonoidHom a := rfl

theorem infinityConstantAngular_field (a : kˣ) :
    fieldUnit v (infinityConstantAngular a) =
      Units.map (inclusion P).toMonoidHom (genUnit (.inl a)) := rfl

end
end Fpt.BrauerReciprocity
