import Fpt.Section03.CharThree.ResidueCohomology
import Fpt.Section03.CharThree.LocalQuotient
import Fpt.Section03.CharThree.GoodReduction

/-! Order of the local Kummer quotient at a unit twist in terms of the
Galois cohomology or cubic roots of its special fibre. -/
namespace Fpt.CharThree
noncomputable section
open Fpt.CompletedPlace IsLocalRing Fpt.Kummer Fpt.EllipticGalois
attribute [local instance] Classical.decEq

private theorem card_torsion_ground {k : Type} [Field k] (W : WeierstrassCurve k) :
    Nat.card (torsionTwo (Points W k))=Nat.card (torsionTwo W.toAffine.Point) := by
  have he : (W.baseChange k).toAffine=W.toAffine := W.map_id
  exact congrArg (fun E : WeierstrassCurve.Affine k => Nat.card (torsionTwo E.Point)) he

variable {k : Type} [Field k] [CharP k 3] (P : Place k)
local notation "K" => FieldAt P
local notation "O" => integers K
local notation "κ" => ResidueField O

theorem card_localQuotient_residue [Finite κ] (a t : O)
    (ha : Valued.v (a:K)=1) (ht : Valued.v (t:K)=1) :
    let ρ := residue O
    let W := shortModel ((t:K)^2*(a:K)) ((t:K)^3*(a:K))
    let W₀ := shortModel ((ρ t)^2*ρ a) ((ρ t)^3*ρ a)
    Nat.card (modTwo W.toAffine.Point)=Nat.card (HOneTwo (geometricCoboundary W₀)) ∧
    Nat.card (modTwo W.toAffine.Point)=Nat.card ((cubicResolvent (ρ a)).rootSet κ)+1 := by
  let : Fintype κ := Fintype.ofFinite _
  let : CharP K 3 := ((inclusion P).charP_iff_charP 3).mp inferInstance
  let ρ := residue O
  have h3 : (3:O)=0 := Subtype.ext (CharP.cast_eq_zero K 3)
  let : CharP κ 3 := (CharP.charP_iff_prime_eq_zero Nat.prime_three).mpr (by
    exact (map_natCast ρ 3).symm.trans ((congrArg ρ h3).trans (map_zero ρ)))
  let W := shortModel ((t:K)^2*(a:K)) ((t:K)^3*(a:K))
  let W₀ := shortModel ((ρ t)^2*ρ a) ((ρ t)^3*ρ a)
  have hra : ρ a≠0 := fun e => (lt_irrefl (1:Γ)) (ha ▸ (residue_zero_iff a).mp e)
  have hrt : ρ t≠0 := fun e => (lt_irrefl (1:Γ)) (ht ▸ (residue_zero_iff t).mp e)
  let : W.HasGoodReduction O := unit_twist_goodReduction P ha ht
  have hW : W.reduction O=W₀ := by
    have h := reduction_short P (t^2*a) (t^3*a)
    change W.reduction O=shortModel (ρ (t^2*a)) (ρ (t^3*a)) at h
    simpa only [map_pow,map_mul,W₀] using h
  have h₂ : Valued.v ((t:K)^2*(a:K))=1 := by rw [map_mul,map_pow,ht,ha]; simp
  have h₃ : Valued.v ((t:K)^3*(a:K))=1 := by rw [map_mul,map_pow,ht,ha]; simp
  have hq := card_localQuotient P ((t:K)^2*(a:K)) ((t:K)^3*(a:K)) h₂ h₃.le
  change Nat.card (modTwo W.toAffine.Point)=Nat.card (torsionTwo (W.reduction O).toAffine.Point) at hq
  rw [hW,←card_torsion_ground] at hq
  exact ⟨hq.trans (card_residue_hOneTwo κ hra hrt).symm,hq.trans (card_rational_torsion κ hra hrt)⟩

end
end Fpt.CharThree
