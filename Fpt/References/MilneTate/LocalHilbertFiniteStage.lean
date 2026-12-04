import Fpt.References.MilneTate.LocalHilbertStageCocycles
import Nyll.GaloisCohomology.Topology.GaloisFiniteStageFunctions

/-! Every continuous Brauer two-cocycle comes from a finite Galois stage.
Once the arguments factor through the stage, the cocycle identity shows
the coefficients already belong to that same field. -/
namespace Fpt.MilneTate.BrauerStage
open Fpt.PoonenStoll Fpt.PoonenStoll.Connecting
noncomputable section
variable {K : Type} [Field K]
local notation "Ks" => SeparableClosure K
local notation "Gk" => Gal(Ks/K)

set_option maxHeartbeats 1000000 in
theorem exists_inflated_cocycle (z : twoCocycles Gk (Brauer.Scalars K)) :
    ∃ (E : Stage K) (zE : finiteCocycles E), inflate E zE = z := by
  haveI : Finite (Set.range z.val) := (isCompact_range z.val.continuous).finite_of_discrete.to_subtype
  let t (p : Gk × Gk) : Set.range z.val := ⟨z.val p,p,rfl⟩
  obtain ⟨E,V,hv⟩ := GaloisCohomology.exists_finiteGalois_factor_continuous_pair t
    (z.val.continuous.subtype_mk _)
  let v (g h : Gal(E/K)) : Brauer.Scalars K := (V g h).val
  have h (g j : Gk) : v (res E g) (res E j) = z.val (g,j) := congrArg Subtype.val (hv g j)
  have coeff (p q : Gal(E/K)) : ∃ x : Coeff E, embed E x = v p q := by
    obtain ⟨g,rfl⟩ := res_surjective E p
    obtain ⟨j,rfl⟩ := res_surjective E q
    let b : Ksˣ := (v (res E g) (res E j) : Additive Ksˣ).toMul
    have inside : (b:Ks) ∈ E.toIntermediateField := by
      rw [← InfiniteGalois.fixedField_fixingSubgroup E.toIntermediateField,IntermediateField.mem_fixedField_iff]
      intro n hn
      have hn' : res E n = 1 := by
        change n ∈ (AlgEquiv.restrictNormalHom E).ker
        rw [IntermediateField.restrictNormalHom_ker]
        exact hn
      have en := z.property n g j
      have e1 := z.property 1 g j
      simp only [← h,map_mul,hn',map_one,one_mul,one_smul] at en e1
      have fixed := add_right_cancel (en.symm.trans e1)
      exact congrArg (fun u : Brauer.Scalars K => (Additive.toMul u).val) fixed
    let x := Units.mk0 (⟨b,inside⟩ : E) (fun hz => b.ne_zero (congrArg Subtype.val hz))
    exact ⟨Additive.ofMul x,Units.ext rfl⟩
  let f (p : Gal(E/K) × Gal(E/K)) : Coeff E := (coeff p.1 p.2).choose
  have fac (g j : Gk) : embed E (f (res E g,res E j)) = z.val (g,j) :=
    (coeff _ _).choose_spec.trans (h g j)
  have coc : f ∈ groupCohomology.cocycles₂ (Rep.ofAlgebraAutOnUnits K E) := by
    apply (groupCohomology.mem_cocycles₂_iff (A:=Rep.ofAlgebraAutOnUnits K E) f).mpr
    rintro g h j
    obtain ⟨g,rfl⟩ := res_surjective E g
    obtain ⟨h,rfl⟩ := res_surjective E h
    obtain ⟨j,rfl⟩ := res_surjective E j
    apply embed_injective E
    rw [map_add (embed E),map_add (embed E),embed_action,← map_mul (res E),← map_mul (res E),fac,fac,fac,fac,add_comm]
    exact z.property g h j
  exact ⟨E,⟨f,coc⟩,Subtype.ext (ContinuousMap.ext fun p => fac p.1 p.2)⟩

end
end Fpt.MilneTate.BrauerStage
