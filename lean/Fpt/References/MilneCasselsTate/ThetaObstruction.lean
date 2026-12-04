import Fpt.References.MilneTate.Cup

/-! The period-index obstruction of an equivariant central extension
presented by a scalar factor. Interchanging the middle two section lifts
identifies its polarization with the cup product of their commutator.
All cochains here are continuous, with discrete coefficients. -/

namespace Fpt.MilneCasselsTate.Theta
open Fpt.Kummer Fpt.PoonenStoll.Connecting Fpt.MilneTate
noncomputable section
variable {G A B : Type*} [Group G] [TopologicalSpace G] [ContinuousMul G]
  [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A] [IsTopologicalAddGroup A]
  [DistribMulAction G A] [ContinuousSMul G A]
  [AddCommGroup B] [TopologicalSpace B] [IsTopologicalAddGroup B]
  [DistribMulAction G B] [ContinuousSMul G B]

/-- A Galois-equivariant system of scalar factors for a section of a
central extension of the two-torsion group. -/
structure Factors (G A B : Type*) [Group G] [AddCommGroup A] [AddCommGroup B]
    [DistribMulAction G A] [DistribMulAction G B] where
  val : A → A → B
  assoc : ∀ a b c, val a b + val (a+b) c = val b c + val a (b+c)
  equivariant : ∀ (g : G) a b, val (g • a) (g • b) = g • val a b

namespace Factors
variable (f : Factors G A B)

/-- The boundary of a degree-one torsor class, calculated with the
chosen equivariant section before passage to cohomology. -/
def obstructionCocycle (x : cocycles G A) : twoCocycles G B :=
  ⟨⟨fun p => f.val (x.val p.1) (p.1 • x.val p.2),
    (continuous_of_discreteTopology (f := fun q : A × A => f.val q.1 q.2)).comp
      ((x.property.1.comp continuous_fst).prodMk (continuous_fst.smul (x.property.1.comp continuous_snd)))⟩,
    fun g h k => by
      change f.val (x.val g) (g • x.val h) + f.val (x.val (g*h)) ((g*h) • x.val k) =
        g • f.val (x.val h) (h • x.val k) + f.val (x.val g) (g • x.val (h*k))
      rw [x.property.2 g h,x.property.2 h k,mul_smul,smul_add,← f.equivariant]
      exact f.assoc _ _ _⟩

private theorem cross (a b c d : A) :
    f.val a b + f.val c d + f.val (a+b) (c+d) =
      (f.val b c - f.val c b) + (f.val a c + f.val b d + f.val (a+c) (b+d)) := by
  calc
    _ = f.val a b + (f.val (a+b) c + f.val ((a+b)+c) d) := by
      rw [f.assoc (a+b) c d]; abel
    _ = f.val b c + f.val a (b+c) + f.val ((a+b)+c) d := by rw [← add_assoc, f.assoc]
    _ = (f.val b c - f.val c b) + (f.val c b + f.val a (c+b) + f.val ((a+c)+b) d) := by
      rw [add_comm c b, add_right_comm a c b]; abel
    _ = (f.val b c - f.val c b) + (f.val a c + (f.val (a+c) b + f.val ((a+c)+b) d)) := by
      rw [← f.assoc a c b, add_assoc (f.val a c)]
    _ = _ := by rw [f.assoc (a+c) b d]; abel

def obstructionValue (x : cocycles G A) : hTwo G B :=
  QuotientAddGroup.mk' _ (f.obstructionCocycle x)

theorem obstruction_principal (a : A) : f.obstructionValue (coboundary G A a) = 0 := by
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  refine ⟨⟨fun g : G => f.val a (g • a-a),
    (continuous_of_discreteTopology (f := f.val a)).comp
      ((continuous_id.smul continuous_const).sub continuous_const)⟩, ?_⟩
  apply Subtype.ext; apply ContinuousMap.ext; rintro ⟨g,h⟩
  change f.val a (g • a-a) + g • f.val a (h • a-a) - f.val a ((g*h) • a-a) =
    f.val (g • a-a) (g • (h • a-a))
  rw [← f.equivariant,mul_smul]
  have eq := f.assoc a (g • a-a) (g • (h • a-a))
  rw [show a+(g • a-a)=g • a by abel,
    show (g • a-a)+g • (h • a-a) = g • (h • a)-a by rw [smul_sub]; abel] at eq
  rw [eq]; abel

variable (e : A →+ A →+ B) (eqv : ∀ (g : G) a b, e (g • a) (g • b) = g • e a b)
  (comm : ∀ a b, f.val a b - f.val b a = e a b)

include comm in
theorem obstruction_add (x y : cocycles G A) :
    f.obstructionValue (x+y) = f.obstructionValue x + f.obstructionValue y +
      cup11 e eqv (QuotientAddGroup.mk' _ y) (QuotientAddGroup.mk' _ x) := by
  let t : C(G,B) := ⟨fun g => f.val (x.val g) (y.val g),
    (continuous_of_discreteTopology (f := fun q : A × A => f.val q.1 q.2)).comp
      (x.property.1.prodMk y.property.1)⟩
  have eq : differential t + f.obstructionCocycle (x+y) =
      f.obstructionCocycle x + f.obstructionCocycle y + cupCocycle e eqv y x := by
    apply Subtype.ext; apply ContinuousMap.ext; rintro ⟨g,h⟩
    change (f.val (x.val g) (y.val g) + g • f.val (x.val h) (y.val h) - f.val (x.val (g*h)) (y.val (g*h))) +
        f.val (x.val g+y.val g) (g • (x.val h+y.val h)) =
      f.val (x.val g) (g • x.val h) + f.val (y.val g) (g • y.val h) + e (y.val g) (g • x.val h)
    rw [← f.equivariant, x.property.2, y.property.2, smul_add]
    have hc := f.cross (x.val g) (y.val g) (g • x.val h) (g • y.val h)
    rw [comm] at hc
    calc
      _ = (f.val (x.val g) (y.val g) + f.val (g • x.val h) (g • y.val h) +
        f.val (x.val g+y.val g) (g • x.val h+g • y.val h)) - f.val (x.val g+g • x.val h) (y.val g+g • y.val h) := by abel
      _ = _ := by rw [hc]; abel
  have hz : (QuotientAddGroup.mk' _ (differential t) : hTwo G B) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr ⟨_,rfl⟩
  rw [cup11_mk]
  unfold obstructionValue
  simpa only [map_add, hz, zero_add] using
    congrArg (QuotientAddGroup.mk' (differential : C(G,B) →+ twoCocycles G B).range) eq

include comm eqv in
theorem obstruction_congr (x y : cocycles G A)
    (h : (QuotientAddGroup.mk' _ x : continuousHOne G A) = QuotientAddGroup.mk' _ y) :
    f.obstructionValue x = f.obstructionValue y := by
  have hz : (QuotientAddGroup.mk' _ (x-y) : continuousHOne G A) = 0 := by rw [map_sub,h,sub_self]
  obtain ⟨a,ha⟩ := (QuotientAddGroup.eq_zero_iff (x-y)).mp hz
  have hxy : x = y+coboundary G A a := by rw [ha]; abel
  have hp : (QuotientAddGroup.mk' _ (coboundary G A a) : continuousHOne G A) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr ⟨_,rfl⟩
  rw [hxy,f.obstruction_add e eqv comm,f.obstruction_principal,hp,map_zero,add_zero]
  simp

/-- The quadratic obstruction on actual continuous cohomology classes. -/
def obstruction (x : continuousHOne G A) : hTwo G B :=
  f.obstructionValue ((QuotientAddGroup.mk'_surjective (coboundary G A).range x).choose)

include comm eqv in
theorem obstruction_mk (x : cocycles G A) :
    f.obstruction (QuotientAddGroup.mk' _ x) = f.obstructionValue x :=
  f.obstruction_congr e eqv comm _ _ (QuotientAddGroup.mk'_surjective _ _).choose_spec

include comm in
theorem polarization (x y : continuousHOne G A) :
    f.obstruction (x+y) = f.obstruction x + f.obstruction y + cup11 e eqv y x := by
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective (coboundary G A).range x
  obtain ⟨y,rfl⟩ := QuotientAddGroup.mk'_surjective (coboundary G A).range y
  rw [← map_add, f.obstruction_mk e eqv comm, f.obstruction_mk e eqv comm,
    f.obstruction_mk e eqv comm]
  exact f.obstruction_add e eqv comm x y

end Factors
end
end Fpt.MilneCasselsTate.Theta
