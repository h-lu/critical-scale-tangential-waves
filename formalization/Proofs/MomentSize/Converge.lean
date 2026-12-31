module
public import Proofs.MomentSize.Linear

/-! Integral convergence of smooth periodic moments with varying scalar coefficients. -/
@[expose] public noncomputable section
namespace Tangential.MomentSize
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection ReflectLift Wall TubeMoment Deformation
open scoped RealInnerProductSpace

variable {g : Geometry} {h a η y : ℝ} {R r f u v : Field} {b : Setup g h R}
  {x : H g.Ω} {q : Line}

variable {T : ℝ} {p l : Line} {F G : ℕ → Line} {A : ℕ → ℝ}


lemma integrate (hp : Scalar T p) : IntegrableOn p (Ico 0 T) :=
  (hp.smooth.continuous.continuousOn.integrableOn_compact isCompact_Icc).mono_set
    Ico_subset_Icc_self

lemma triangle (hp : Scalar T p) (hq : Scalar T q) :
    amount T (p+q) ≤ amount T p + amount T q := by
  unfold amount
  rw [← integral_add (integrate hp).abs (integrate hq).abs]
  exact integral_mono (integrate (hp.add hq)).abs
    ((integrate hp).abs.add (integrate hq).abs) fun _ => abs_add_le _ _

lemma multiple (a : ℝ) (p : Line) : amount T (a • p) = |a| * amount T p := by
  simp only [amount,Pi.smul_apply,smul_eq_mul,abs_mul,integral_const_mul]

structure Converges (T : ℝ) (F : ℕ → Line) (p : Line) : Prop where
  terms : ∀ i, Scalar T (F i)
  limit : Scalar T p
  small : Tendsto (fun i => amount T (F i - p)) atTop (𝓝 0)

lemma Converges.add (hp : Converges T F p) (hq : Converges T G q) :
    Converges T (fun i => F i + G i) (p+q) := by
  refine ⟨fun i => (hp.terms i).add (hq.terms i),hp.limit.add hq.limit,?_⟩
  refine squeeze_zero (fun _ => amount_nonneg _ _) (fun i => ?_) (by
    simpa only [add_zero] using hp.small.add hq.small)
  rw [add_sub_add_comm]
  exact triangle ((hp.terms i).sub hp.limit) ((hq.terms i).sub hq.limit)

lemma Converges.smul (hp : Converges T F p) (ha : Tendsto A atTop (𝓝 a)) :
    Converges T (fun i => A i • F i) (a • p) := by
  refine ⟨fun i => (hp.terms i).smul _,hp.limit.smul _,?_⟩
  have he := (ha.abs.mul hp.small).add ((ha.sub_const a).abs.mul_const (amount T p))
  simp only [mul_zero,sub_self,abs_zero,zero_mul,add_zero] at he
  refine squeeze_zero (fun _ => amount_nonneg _ _) (fun i => ?_) he
  have hh := triangle (((hp.terms i).sub hp.limit).smul (A i)) (hp.limit.smul (A i-a))
  rw [multiple,multiple] at hh
  refine le_trans (le_of_eq ?_) hh
  congr 1
  module

end Tangential.MomentSize
