module
public import Proofs.Wall.Equation

/-! Bounded coefficients act on each restricted mass space. -/
@[expose] public noncomputable section
namespace Tangential.Wall
open MeasureTheory Filter Set
open scoped RealInnerProductSpace
variable {S : Set Pt}

lemma prodL (g : SupField) {f : Field} (h : L S f) : L S ((g : Field)*f) := by
  refine (h.const_mul ‖g‖).mono (g.continuous.aestronglyMeasurable.mul h.aestronglyMeasurable)
    (Eventually.of_forall fun p => ?_)
  simp only [Pi.mul_apply,norm_mul,norm_norm]
  exact mul_le_mul_of_nonneg_right (g.norm_coe_le_norm p) (norm_nonneg _)

def mulF (g : SupField) (u : H S) : H S := (prodL g (Lp.memLp u)).toLp _

lemma mul_ae (g : SupField) (u : H S) :
    ⇑(mulF g u) =ᵐ[μ S] (g : Field) * ⇑u := (prodL g (Lp.memLp u)).coeFn_toLp

lemma mul_norm (g : SupField) (u : H S) : ‖mulF g u‖ ≤ ‖g‖ * ‖u‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [mul_ae g u] with p hp
  rw [hp,Pi.mul_apply,norm_mul]
  exact mul_le_mul_of_nonneg_right (g.norm_coe_le_norm p) (norm_nonneg _)

def mulLin : SupField →ₗ[ℝ] H S →ₗ[ℝ] H S :=
  LinearMap.mk₂ ℝ mulF
    (fun g h x => Lp.ext <| (mul_ae _ _).trans <|
      (EventuallyEq.of_eq (add_mul (g : Field) (h : Field) (x : Field))).trans
        ((Lp.coeFn_add ..).trans ((mul_ae ..).add (mul_ae ..))).symm)
    (fun a g x => Lp.ext <| (mul_ae _ _).trans <|
      (EventuallyEq.of_eq (smul_mul_assoc a (g : Field) (x : Field))).trans
        ((Lp.coeFn_smul a (mulF g x)).trans ((mul_ae g x).const_smul a)).symm)
    (fun g x y => Lp.ext <| (mul_ae _ _).trans <|
      (EventuallyEq.rfl.mul (Lp.coeFn_add ..)).trans <|
      (EventuallyEq.of_eq (mul_add (g : Field) (x : Field) (y : Field))).trans
        ((Lp.coeFn_add ..).trans ((mul_ae ..).add (mul_ae ..))).symm)
    (fun a g x => Lp.ext <| (mul_ae _ _).trans <|
      (EventuallyEq.rfl.mul (Lp.coeFn_smul ..)).trans <|
      (EventuallyEq.of_eq (mul_smul_comm a (g : Field) (x : Field))).trans
        ((Lp.coeFn_smul a (mulF g x)).trans ((mul_ae g x).const_smul a)).symm)

def mult : SupField →L[ℝ] H S →L[ℝ] H S :=
  mulLin.mkContinuous₂ 1 fun g x => by
    rw [one_mul]
    exact mul_norm g x

lemma mult_ae (g : SupField) (u : H S) :
    ⇑(mult g u) =ᵐ[μ S] (g : Field) * ⇑u := mul_ae g u

lemma mult_rep (g : SupField) {f : Field} {u : H S} (h : ⇑u =ᵐ[μ S] f) :
    ⇑(mult g u) =ᵐ[μ S] (g : Field) * f :=
  (mult_ae g u).trans (EventuallyEq.rfl.mul h)

lemma mult_norm (g : SupField) (u : H S) : ‖mult g u‖ ≤ ‖g‖ * ‖u‖ := mul_norm g u

lemma mult_pair (g : SupField) (u v : H S) : ⟪mult g u,v⟫ = ⟪u,mult g v⟫ := by
  rw [inner_eq (mult_ae g u) EventuallyEq.rfl,inner_eq EventuallyEq.rfl (mult_ae g v)]
  simp only [Pi.mul_apply,mul_assoc,mul_left_comm]

lemma mult_mul (g h : SupField) (u : H S) : mult g (mult h u) = mult (g*h) u :=
  Lp.ext ((mult_rep g (mult_ae h u)).trans
    ((EventuallyEq.of_eq (mul_assoc (g : Field) (h : Field) ⇑u).symm).trans (mult_ae (g*h) u).symm))

end Tangential.Wall
