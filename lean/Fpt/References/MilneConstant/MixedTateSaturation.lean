import Fpt.References.MilneConstant.MorphismDivision
import Fpt.References.MilneConstant.MixedTateComparison

/-! Saturation of the integral span of geometric Tate actions and the
resulting integral mixed Tate theorem under the two geometric inputs. -/
namespace Fpt.MilneConstant.TateGraph
open CategoryTheory AlgebraicGeometry MonoidalCategory MonObj AddCommGroup
open scoped TensorProduct
universe u
noncomputable section
local notation "R" => ℤ_[2]
variable {k K : Type u} [Field k] [CharP k 3] [Field K] [Algebra k K] [IsAlgClosed K] [IsSepClosure k K]
variable {J E : Over (Spec (.of k))} [GrpObj J] [IsAbelianVariety J] [GrpObj E] [IsAbelianVariety E]
local notation "X" => Gp (K:=K) J
local notation "Y" => Gp (K:=K) E
local notation "P" => geometricMixedSpan (K:=K) (J:=J) (E:=E)

private theorem even_or_odd_padic (r : R) : (∃ d, r=2*d) ∨ ∃ d, r=1+2*d := by
  have even (x : R) (hx : PadicInt.toZMod x=0) : (2:R) ∣ x := by
    change x∈RingHom.ker (PadicInt.toZMod : R →+* ZMod 2) at hx
    rw [PadicInt.ker_toZMod,PadicInt.maximalIdeal_eq_span_p,Ideal.mem_span_singleton] at hx
    exact hx
  have bits : ∀ a : ZMod 2, a=0 ∨ a=1 := by decide
  rcases bits (PadicInt.toZMod r) with h|h
  · exact Or.inl (even _ h)
  · obtain ⟨d,hd⟩ := even (r-1) (by rw [map_sub,map_one,h,sub_self])
    exact Or.inr ⟨d,by rw [←hd]; abel⟩

def morphismTate (f : J ⟶ E) [IsMonHom f] : T X →ₗ[R] T Y := tateModule.map (onGeometricPoints f)

private theorem morphismTate_one : morphismTate (K:=K) (1 : J ⟶ E)=0 := by
  apply LinearMap.ext; intro x; apply Subtype.ext; funext n
  apply Additive.toMul.injective
  change (x.1 n).toMul ≫ (1 : J ⟶ E)=1
  exact MonObj.comp_one _

private theorem morphismTate_mul (f g : J ⟶ E) [IsMonHom f] [IsMonHom g] :
    morphismTate (K:=K) (f*g)=morphismTate f + morphismTate g := by
  apply LinearMap.ext; intro x; apply Subtype.ext; funext n
  apply Additive.toMul.injective
  exact MonObj.comp_mul (x.1 n).toMul f g

/-- Every element of the completed span agrees modulo two with the action
of one actual ground-field morphism. -/
theorem mixed_mod_two {w : T X →ₗ[R] T Y} (hw : w∈P) :
    ∃ (f : J ⟶ E) (_hf : IsMonHom f) (v : T X →ₗ[R] T Y), v∈P ∧ w=morphismTate f+2 • v := by
  change w∈Submodule.span R _ at hw
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨f,hf,rfl⟩ := hw
    exact ⟨f,hf,0,Submodule.zero_mem _,by simp [morphismTate]⟩
  | zero => exact ⟨1,inferInstance,0,Submodule.zero_mem _,by simp [morphismTate_one]⟩
  | add v w hv hw ihv ihw =>
    obtain ⟨f,hf,s,hs,eq⟩ := ihv
    obtain ⟨g,hg,t,ht,eq'⟩ := ihw
    exact ⟨f*g,inferInstance,s+t,Submodule.add_mem _ hs ht,by rw [eq,eq',morphismTate_mul,smul_add];abel⟩
  | smul a w hw ih =>
    rcases even_or_odd_padic a with ⟨d,hd⟩|⟨d,hd⟩
    · refine ⟨1,inferInstance,d • w,Submodule.smul_mem _ d hw,?_⟩
      rw [hd,mul_smul,morphismTate_one,zero_add,two_smul,two_smul]
    · obtain ⟨f,hf,v,hv,eq⟩ := ih
      refine ⟨f,hf,v+d • w,Submodule.add_mem _ hv (Submodule.smul_mem _ d hw),?_⟩
      calc a • w = w+(2:R) • (d • w) := by rw [hd,add_smul,one_smul,mul_smul]
           _ = (morphismTate f+2 • v)+(2:R) • (d • w) := congrArg (· + (2:R) • (d • w)) eq
           _ = _ := by simp only [smul_add,two_smul];abel

theorem saturated_mixed_span {u : T X →ₗ[R] T Y} (even : (2:R) • u∈P) : u∈P := by
  obtain ⟨f,hf,v,hv,h⟩ := mixed_mod_two even
  have he : morphismTate f=(2:R) • (u-v) := by
    calc morphismTate f = (2:R) • u-2 • v := eq_sub_of_add_eq h.symm
         _ = _ := by rw [smul_sub];simp only [two_smul]
  obtain ⟨g,hg,_,hz⟩ := divide_morphism_of_divisible_tate f (u-v) he
  have mem : morphismTate (K:=K) g∈P := Submodule.subset_span ⟨g,hg,rfl⟩
  change morphismTate g=u-v at hz
  rw [←sub_add_cancel u v,←hz]
  exact Submodule.add_mem _ mem hv

theorem saturated_mixed_span_pow {u : T X →ₗ[R] T Y} (n : ℕ) (h : (2:R)^n • u∈P) : u∈P := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    apply ih
    apply saturated_mixed_span
    rwa [←mul_smul,←pow_succ']

/-- Ordinary ground-field isomorphism finiteness of the abelian varieties
which admit an isogeny from the fixed source. -/
def FiniteIsogenyClass (A : Over (Spec (.of k))) [GrpObj A] : Prop :=
  ∃ models : Finset (Over (Spec (.of k))), ∀ (B : Over (Spec (.of k))) [GrpObj B]
    [IsAbelianVariety B] (q : A ⟶ B) [IsIsogeny q], ∃ C∈models, Nonempty (B ≅ C)

/-- The integral mixed Tate homomorphism theorem from isogeny-class
finiteness and rational semisimplicity. The Galois-equivariant map is
itself an integral linear combination of ground-field homomorphisms. -/
theorem integral_mixed_tate
    [IsSemisimpleRing (ℚ_[2] ⊗[R] (geometricTateAlgebra (K:=K) (J:=J) (E:=E)))]
    (finite_class : FiniteIsogenyClass (J ⊗ E)) (u : T X →ₗ[R] T Y)
    (equivariance : ∀ σ t, u (tateModule.map (pointAction J σ) t)=
      tateModule.map (pointAction E σ) (u t)) : u∈P := by
  classical
  let M (n : ℕ) := (exists_models u equivariance n).some
  obtain ⟨models,h⟩ := finite_class
  choose C hC e using fun n => h (M n).carrier (M n).q
  let label (n : ℕ) : models := ⟨C n,hC n⟩
  obtain ⟨r,hr⟩ := mixed_tate_of_finite_models u M label (fun {m n} he => by
    have eq : C m=C n := congrArg Subtype.val he
    exact ⟨(e m).some.trans ((eqToIso eq).trans (e n).some.symm)⟩)
  exact saturated_mixed_span_pow r hr

end
end Fpt.MilneConstant.TateGraph
