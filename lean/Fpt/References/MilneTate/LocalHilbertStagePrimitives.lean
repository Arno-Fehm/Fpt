import Fpt.References.MilneTate.LocalHilbertFiniteStage

/-! A continuous trivializing cochain descends after a finite enlargement
of any specified stage. Its values need not lie in the initial field:
we adjoin their finite set explicitly. -/
namespace Fpt.MilneTate.BrauerStage
open Fpt.PoonenStoll Fpt.PoonenStoll.Connecting
noncomputable section
variable {K : Type} [Field K]
local notation "Ks" => SeparableClosure K
local notation "Gk" => Gal(Ks/K)

theorem res_eq_of_le {E J : Stage K} (h : E ≤ J) {g j : Gk} (he : res J g = res J j) :
    res E g = res E j := by
  apply AlgEquiv.ext
  intro x
  apply Subtype.ext
  let t : J := ⟨x,h x.property⟩
  have et := congrArg (fun σ : Gal(J/K) => (σ t : Ks)) he
  calc
    _ = g (x:Ks) := g.restrictNormal_commutes E x
    _ = ((res J g) t : Ks) := (g.restrictNormal_commutes J t).symm
    _ = ((res J j) t : Ks) := et
    _ = j (x:Ks) := j.restrictNormal_commutes J t
    _ = _ := (j.restrictNormal_commutes E x).symm

theorem exists_inflated_primitive (E₀ : Stage K) (u : C(Gk,Brauer.Scalars K)) :
    ∃ (J : Stage K), E₀ ≤ J ∧ ∃ f : Gal(J/K) → Coeff J,
      ∀ g : Gk, embed J (f (res J g)) = u g := by
  classical
  haveI : Finite (Set.range u) := (isCompact_range u.continuous).finite_of_discrete.to_subtype
  let t (p : Gk × Gk) : Set.range u := ⟨u p.1,p.1,rfl⟩
  obtain ⟨E,v,hv⟩ := GaloisCohomology.exists_finiteGalois_factor_continuous_pair t
    ((u.continuous.comp continuous_fst).subtype_mk _)
  let values := Set.range (fun s : Set.range u => ((s.val : Additive Ksˣ).toMul : Ks))
  haveI : Finite values := (Set.finite_range _).to_subtype
  let U := FiniteGaloisIntermediateField.adjoin K values
  let J := (E₀ ⊔ E) ⊔ U
  have hE : E ≤ J := le_trans le_sup_right le_sup_left
  have hU : U ≤ J := le_sup_right
  have inside (g : Gk) : ((u g : Additive Ksˣ).toMul : Ks) ∈ J.toIntermediateField :=
    hU (FiniteGaloisIntermediateField.subset_adjoin K values ⟨⟨u g,g,rfl⟩,rfl⟩)
  let y (g : Gk) : J := ⟨(u g : Additive Ksˣ).toMul,inside g⟩
  let out (a : Gal(J/K)) := (res_surjective J a).choose
  let f (a : Gal(J/K)) : Coeff J := Additive.ofMul (Units.mk0 (y (out a))
    (fun hx => (u (out a) : Additive Ksˣ).toMul.ne_zero (congrArg Subtype.val hx)))
  refine ⟨J,le_trans le_sup_left le_sup_left,f,fun g => ?_⟩
  let h := out (res J g)
  have eh : res E h = res E g := res_eq_of_le hE (res_surjective J (res J g)).choose_spec
  have uh : (v (res E h) (res E 1)).val = u h := congrArg Subtype.val (hv h 1)
  have ug : (v (res E g) (res E 1)).val = u g := congrArg Subtype.val (hv g 1)
  calc
    embed J (f (res J g)) = u h := Units.ext rfl
    _ = u g := by rw [← uh,← ug,eh]

end
end Fpt.MilneTate.BrauerStage
