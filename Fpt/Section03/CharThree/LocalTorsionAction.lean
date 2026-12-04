import Fpt.Section03.CharThree.TorsionAction
import Fpt.Section03.CharThree.WildCubic
import Fpt.Section03.General.EllipticLocalisation

/-! At a simple sign prime the three nonzero geometric two-torsion points
are conjugate over the completed field, for every quadratic twist. -/

namespace Fpt.CharThree
noncomputable section
open Polynomial CompletedPlace Fpt.EllipticGalois Fpt.Kummer
attribute [local instance] Classical.decEq

variable {k : Type} [Field k] [CharP k 3]

/-- Labelling the nonzero points of the geometric 2-torsion by the three roots. -/
def torsionLabels {K : Type} [Field K] [CharP K 3] {a t : K} (ha : a≠0) (ht : t≠0) :
    {v : GeometricTwoTorsion a t (SeparableClosure K) // v≠0} ≃ Fin 3 := by
  let S := SeparableClosure K
  let f := cubicResolvent a
  let e := Equiv.ofBijective (geometricRootPoint (L:=S) ha ht) (geometricRootPoint_bijective ha ht)
  have hsep : f.Separable := cubicResolvent_separable ha
  have hc : Fintype.card (f.rootSet S)=3 :=
    (card_rootSet_eq_natDegree hsep (IsSepClosed.splits_codomain f hsep)).trans (cubicResolvent_degree a)
  exact e.symm.trans (Fintype.equivFinOfCardEq hc)

/-- The local absolute Galois action is transitive on the nonidentity points. -/
theorem geometric_torsion_transitive {P a : k[X]} (hp : Irreducible P) (hd : P∣a) (hs : ¬P^2∣a)
    {t : FieldAt (some (primePlace hp) : Place k)} (ht : t≠0) :
    let K := FieldAt (some (primePlace hp) : Place k)
    let a₀ := polynomialMap (some (primePlace hp)) a
    ∀ x y : GeometricTwoTorsion a₀ t (SeparableClosure K), x≠0 → y≠0 →
      ∃ σ : SeparableClosure K ≃ₐ[K] SeparableClosure K, σ • x=y := by
  let Q : Place k := some (primePlace hp)
  let K := FieldAt Q
  let : CharP K 3 := ((inclusion Q).charP_iff_charP 3).mp inferInstance
  let a₀ := polynomialMap Q a
  let S := SeparableClosure K
  have ha : a₀≠0 := by
    intro h
    have he := value_of_simple_prime hp hd hs
    change Valued.v a₀=WithZero.exp (-1:ℤ) at he
    rw [h,map_zero] at he
    exact WithZero.exp_ne_zero he.symm
  change ∀ x y : GeometricTwoTorsion a₀ t S, x≠0 → y≠0 → ∃ σ : S ≃ₐ[K] S, σ • x=y
  intro x y hx hy
  let qx : {v : GeometricTwoTorsion a₀ t S // v≠0} := ⟨x,hx⟩
  let qy : {v : GeometricTwoTorsion a₀ t S // v≠0} := ⟨y,hy⟩
  obtain ⟨r,hr⟩ := (geometricRootPoint_bijective (L:=S) ha ht).2 qx
  obtain ⟨s,hz⟩ := (geometricRootPoint_bijective (L:=S) ha ht).2 qy
  obtain ⟨σ,hσ⟩ := local_resolvent_conjugacy (L:=S) hp hd hs (mem_rootSet.mp r.property).2 (mem_rootSet.mp s.property).2
  have hgr : galoisRoot (cubicResolvent a₀) σ r=s := Subtype.ext hσ
  refine ⟨σ,?_⟩
  change σ • qx.val=qy.val
  rw [←hr,←hz,geometricRootPoint_equivariant,hgr]

/-- For points with the discrete topology the induced action on their geometric
two-torsion is continuous. -/
theorem continuous_geometric_torsion (K : Type) [Field K] (a t : K) :
    ContinuousSMul (SeparableClosure K ≃ₐ[K] SeparableClosure K) (GeometricTwoTorsion a t (SeparableClosure K)) := by
  let S := SeparableClosure K
  let W := shortModel (t^2*a) (t^3*a)
  constructor
  exact (continuous_fst.smul (continuous_subtype_val.comp continuous_snd)
    : Continuous (fun z : (S ≃ₐ[K] S) × GeometricTwoTorsion a t S => z.1 • (z.2.val : Points W S))).subtype_mk _

/-- A principal geometric two-torsion cocycle is also principal in the
cochain model used for the local Selmer conditions. -/
theorem subsingleton_hOneTwo_of_principal (K : Type) [Field K] (a t : K)
    (h : let S := SeparableClosure K
      ∀ c : (S ≃ₐ[K] S) → GeometricTwoTorsion a t S, Continuous c →
      (∀ g h, c (g*h)=c g+g • c h) → ∃ q : GeometricTwoTorsion a t S, ∀ g, c g=g • q-q) :
    Subsingleton (HOneTwo (geometricCoboundary (shortModel (t^2*a) (t^3*a)))) := by
  let S := SeparableClosure K
  let W := shortModel (t^2*a) (t^3*a)
  let A := Points W S
  let G := S ≃ₐ[K] S
  let d := geometricCoboundary W
  have principal (z : torsionTwo (cocycles G A)) : z∈(boundaryTwo d).range := by
    have hz (g : G) : 2 • z.val.val g=0 := congrArg (fun c : cocycles G A => c.val g) z.property
    let c : G → GeometricTwoTorsion a t S := fun g => ⟨z.val.val g,hz g⟩
    have hc : Continuous c := z.val.property.1.subtype_mk _
    have he : ∀ g j, c (g*j)=c g+g • c j := fun g j => Subtype.ext (z.val.property.2 g j)
    obtain ⟨q,hq⟩ := h c hc he
    refine ⟨q,Subtype.ext (Subtype.ext (funext fun g => ?_))⟩
    exact (congrArg Subtype.val (hq g)).symm
  have van (x : HOneTwo d) : x=0 := by
    obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective _ x
    exact (QuotientAddGroup.eq_zero_iff z).mpr (principal z)
  exact ⟨fun x y => (van x).trans (van y).symm⟩

end
end Fpt.CharThree
