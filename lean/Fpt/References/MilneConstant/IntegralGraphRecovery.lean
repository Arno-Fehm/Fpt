import Fpt.References.MilneConstant.AlgebraicTateGenerators
import Fpt.References.MilneConstant.TateGraphRecovery

/-! Recovering the mixed Tate homomorphism on the integral lattice.
Only one inner inverse in the rational endomorphism algebra is used. -/
namespace Fpt.MilneConstant.TateGraph
open AddCommGroup
noncomputable section
local notation "R" => ℤ_[2]
variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]

def tateProd : T (X×Y) ≃ₗ[R] T X × T Y where
  toFun t := (tateModule.map (AddMonoidHom.fst X Y) t,tateModule.map (AddMonoidHom.snd X Y) t)
  invFun v := tateModule.map (AddMonoidHom.inl X Y) v.1 + tateModule.map (AddMonoidHom.inr X Y) v.2
  left_inv t := by
    apply Subtype.ext; funext n
    change ((t.1 n).1,0)+(0,(t.1 n).2)=t.1 n
    simp
  right_inv v := by
    apply Prod.ext <;> apply Subtype.ext <;> funext n
    · change (v.1.1 n)+0=v.1.1 n; simp
    · change 0+(v.2.1 n)=v.2.1 n; simp
  map_add' x y := Prod.ext (map_add _ _ _) (map_add _ _ _)
  map_smul' r x := Prod.ext (map_smul _ _ _) (map_smul _ _ _)

def tateFirstProjector : Module.End R (T (X×Y)) :=
  (tateModule.map (AddMonoidHom.inl X Y)).comp (tateModule.map (AddMonoidHom.fst X Y))

def tateMixedEntry (b : Module.End R (T (X×Y))) : T X →ₗ[R] T Y :=
  (tateModule.map (AddMonoidHom.snd X Y)).comp (b.comp (tateModule.map (AddMonoidHom.inl X Y)))

/-- If the rational endomorphism `a = pr₁ g` has an inner inverse,
clearing its denominator gives `a b a = 2^k a`. This single equation
extracts a multiple of the arbitrary mixed homomorphism as an actual
matrix entry, integrally. -/
theorem recover_scaled_tate_graph (u : T X →ₗ[R] T Y) (g b : Module.End R (T (X×Y))) (k m : ℕ)
    (inner : (tateFirstProjector * g)*b*(tateFirstProjector*g)=(2:R)^k • (tateFirstProjector*g))
    (up : ∀ t, graphDifference u (g t)=0)
    (down : ∀ t, graphDifference u t=0 → (2:ℤ)^m • t∈LinearMap.range g) :
    (2:R)^k • u=tateMixedEntry (g*b) := by
  let fstT := tateModule.map (ℓ:=2) (AddMonoidHom.fst X Y)
  let sndT := tateModule.map (ℓ:=2) (AddMonoidHom.snd X Y)
  let inlT := tateModule.map (ℓ:=2) (AddMonoidHom.inl X Y)
  let a := tateFirstProjector*g
  have ga (t) : sndT (g t)=u (fstT (g t)) := sub_eq_zero.mp (up t)
  have fi (x : T X) : fstT (inlT x)=x := rfl
  apply LinearMap.ext
  intro x
  let s := tateProd.symm (x,u x)
  have hs : (tateProd s : T X × T Y)=(x,u x) := tateProd.apply_symm_apply _
  have hfst : fstT s=x := congrArg Prod.fst hs
  have hsnd : sndT s=u x := congrArg Prod.snd hs
  obtain ⟨t,ht⟩ := down s (by change sndT s-u (fstT s)=0;rw [hfst,hsnd,sub_self])
  have hat : a t=(2:ℤ)^m • inlT x := by
    change inlT (fstT (g t))=_
    rw [ht,map_zsmul,hfst,map_zsmul]
  have he := congrArg (fun w : Module.End R (T (X×Y)) => w t) inner
  change a (b (a t))=(2:R)^k • a t at he
  rw [hat,map_zsmul,map_zsmul,smul_comm] at he
  have cancel (v w : T (X×Y)) (e : (2:ℤ)^m • v=(2:ℤ)^m • w) : v=w := by
    apply sub_eq_zero.mp
    exact tateModule.eq_zero_of_pow_zsmul_eq_zero (k:=m) (by change (2:ℤ)^m • (v-w)=0; rw [smul_sub,e,sub_self])
  have hx := congrArg fstT (cancel _ _ he)
  change fstT (inlT (fstT (g (b (inlT x)))))=fstT ((2:R)^k • inlT x) at hx
  rw [fi,map_smul,fi] at hx
  change (2:R)^k • u x=sndT (g (b (inlT x)))
  rw [ga,hx,map_smul]

end
end Fpt.MilneConstant.TateGraph
