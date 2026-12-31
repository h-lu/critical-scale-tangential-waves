module
public import Proofs.Fourier.Tensor

/-! L² second derivatives suffice to test a classical eigenfunction against
the entire weak form domain on either quotient. -/
@[expose] public noncomputable section
namespace Tangential
open MeasureTheory Set
open scoped ContDiff

structure StrongMode (t : Option ℝ) (U : Field) (a : ℝ) (f : Field) : Prop where
  smooth : ContDiff ℝ 2 f
  form : CellForm t (jet f)
  xx : L2Cell t (dx (dx f))
  yy : L2Cell t (dy (dy f))
  eq : ∀ x, -lap f x + 2 * U x * f x = a * f x

namespace StrongMode
variable {t : Option ℝ} {U f : Field} {a : ℝ} (hf : StrongMode t U a f)
include hf

lemma allowed : Allowed t f := hf.form.pair.1.val
lemma l2 : L2Cell t f := hf.form.l2

lemma kernel : CellKernel t (fun x => U x - a/2) f := by
  refine ⟨hf.smooth,hf.allowed,hf.l2,fun x => ?_⟩
  linarith [hf.eq x]

lemma xpartial : FormPartial t (1,0) (dx f) (dx (dx f)) :=
  ⟨partial_x_classical (contDiff_dx hf.smooth (by decide)),hf.allowed.dx,hf.allowed.dx.dx,
    hf.form.pair.1.derL2,hf.xx⟩

lemma ypartial : FormPartial t (0,1) (dy f) (dy (dy f)) :=
  ⟨partial_y_classical (contDiff_dy hf.smooth (by decide)),hf.form.pair.2.der,
    hf.form.pair.2.der.dy (diff_dy hf.smooth),hf.form.pair.2.derL2,hf.yy⟩

theorem weak {v : Jet} (hv : CellForm t v) :
    energy t U v (jet f) = a * pair t v.1 f := by
  have hx := hv.pair.1.mul hf.xpartial
  have hy := hv.pair.2.mul hf.ypartial
  have he : cross U v (jet f) =
      (v.2.1*dx f + v.1*dx (dx f)) + (v.2.2*dy f + v.1*dy (dy f)) +
      (fun x => a * (v.1 x * f x)) := by
    funext x
    have hh := congrArg (fun r => v.1 x*r) (hf.eq x)
    simp only [cross,jet,lap,Pi.add_apply,Pi.mul_apply] at hh ⊢
    linarith only [hh]
  have hi : IntegrableOn (fun x => a * (v.1 x * f x)) (region t) :=
    (hv.l2.integrable_mul hf.l2).const_mul a
  rw [energy,he,integral_add' (hx.derL1.add hy.derL1) hi,integral_add' hx.derL1 hy.derL1,
    hx.x_zero,hy.y_zero,zero_add,zero_add,integral_const_mul,pair]

lemma energy_left {v : Jet} (hv : CellForm t v) :
    energy t U (jet f) v = a * pair t f v.1 := by
  rw [energy_comm,hf.weak hv,pair_comm]

lemma below {b : ℝ} (hab : a < b) (hm : 0 < pair t f f) :
    Below (CellForm t) (cellMass t) (cellQ t U) b (jet f) := by
  have hh : pair t f f = cellMass t (jet f) := pair_self t f
  rw [hh] at hm
  refine ⟨hf.form,hm,?_⟩
  rw [← energy_self,hf.weak hf.form]
  rw [show (jet f).1 = f from rfl,hh]
  exact mul_lt_mul_of_pos_right hab hm

end StrongMode

lemma periodic_bound {p : Line} {T : ℝ} (ht : 0 < T) (hc : Continuous p)
    (hp : Function.Periodic p T) : ∃ C : ℝ, ∀ z, |p z| ≤ C := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := 0) (b := T)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨C,fun z => ?_⟩
  obtain ⟨n,hn,_⟩ := existsUnique_sub_zsmul_mem_Ico ht z 0
  rw [zero_add] at hn
  simpa only [Function.Periodic.sub_zsmul_eq hp,Real.norm_eq_abs] using
    hC _ (Ico_subset_Icc_self hn)

lemma localized_tensor {p q : Line} {T : ℝ} (ht : 0 < T) (hp : NormalDecay (liftLine p))
    (hq : testZ (some T) q) : Localized (some T) (tensor p q) := by
  obtain ⟨_,hb⟩ := periodic_bound ht hq.1.continuous hq.2
  rw [show tensor p q = (fun x : Pt => q x.2)*liftLine p by ext; exact mul_comm _ _]
  exact Localized.of_factor hq.1.continuous (Angle.localL1 hq.1.continuous) hb hp

theorem LineMode.tensor_mode {V p : Line} {a T : ℝ} (hp : LineMode V a p)
    (hV : Confines V) (hm : MatchedLine V) (ht : 0 < T) (j : ℤ) :
    StrongMode (some T) (liftLine V) (a+(Angle.freq T j)^2) (tensor p (Angle.q T j)) := by
  have hq := Angle.test ht j
  have hh := hp.decay hV
  have hc : ContDiff ℝ 2 (tensor p (Angle.q T j)) :=
    (hp.1.comp contDiff_fst).mul ((hq.1.of_le (by simp)).comp contDiff_snd)
  refine ⟨hc,jet_form (hc.of_le (by decide)) ⟨ht,funext fun x =>
    congrArg (p x.1 * ·) ((show Function.Periodic _ T from hq.2) x.2)⟩
    ((localized_tensor ht hh hq).confined ?_ ?_),?_,?_,fun x => ?_⟩
  · rw [dx_tensor]
    exact localized_tensor ht (hp.first_decay hV hm) hq
  · rw [dy_tensor]
    exact localized_tensor ht hh hq.der
  · rw [dx_tensor,dx_tensor]
    exact (localized_tensor ht (hp.second_decay hV hm) hq).l2
  · rw [dy_tensor,dy_tensor]
    exact (localized_tensor ht hh hq.der.der).l2
  simp only [lap,dx_tensor,dy_tensor,Pi.add_apply,tensor,liftLine,Angle.dd]
  linarith only [congrArg (· * Angle.q T j x.2) (hp.2.2.2 x.1)]

end Tangential

