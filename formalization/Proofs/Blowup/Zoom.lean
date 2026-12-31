module
public import Proofs.Blowup.Poisson

@[expose] public noncomputable section
namespace Tangential.Wall.Blowup
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {f : Field} {h : ℝ}

/-- Translation and dilation in Cartesian coordinates. -/
def move (x : Pt) (h : ℝ) (z : Pt) := x + h • z
def lens (x : Pt) (h : ℝ) (u : Field) : Field := u ∘ move x h

lemma move_smooth (x : Pt) (h : ℝ) : ContDiff ℝ ∞ (move x h) :=
  contDiff_const.add (contDiff_id.const_smul h)

lemma lens_smooth {m : ℕ∞ω} (hf : ContDiff ℝ m f) (x : Pt) (h : ℝ) :
    ContDiff ℝ m (lens x h f) :=
  hf.comp (contDiff_const.add (contDiff_id.const_smul h))

lemma lens_x (hf : Differentiable ℝ f) (x : Pt) (h : ℝ) :
    dx (lens x h f) = h • lens x h (dx f) := by
  funext z
  have hd := (slice_x hf (move x h z)).comp z.1
    (((hasDerivAt_id' _).const_mul h).const_add x.1)
  rw [mul_one] at hd
  exact hd.deriv.trans (mul_comm _ _)

lemma lens_y (hf : Differentiable ℝ f) (x : Pt) (h : ℝ) :
    dy (lens x h f) = h • lens x h (dy f) := by
  funext z
  have hd := (slice_y hf (move x h z)).comp z.2
    (((hasDerivAt_id' _).const_mul h).const_add x.2)
  rw [mul_one] at hd
  exact hd.deriv.trans (mul_comm _ _)

lemma lens_lap (hf : ContDiff ℝ 2 f) (x : Pt) (h : ℝ) :
    lap (lens x h f) = h^2 • lens x h (lap f) := by
  rw [lap,lens_x (hf.differentiable (by simp)),lens_y (hf.differentiable (by simp)),
    dx_smul,dy_smul,lens_x (diff_dx hf),lens_y (diff_dy hf),smul_smul,smul_smul,← sq,← smul_add]
  rfl

lemma increment (hs : ContDiff ℝ ∞ f) (x z : Pt) (hh : 0 < h) :
    ∃ r ∈ Ioo 0 h, fderiv ℝ f (move x r z) z = (f (move x h z)-f x)/h := by
  have he (r) : HasDerivAt (fun t => f (move x t z)) (fderiv ℝ f (move x r z) z) r := by
    have hm : HasDerivAt (fun t => move x t z) z r := by
      simpa only [one_smul] using! ((hasDerivAt_id' r).smul_const z).const_add x
    exact (hs.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r hm
  simpa only [move,zero_smul,add_zero,sub_zero] using
    exists_hasDerivAt_eq_slope _ _ hh (fun r _ => (he r).continuousAt.continuousWithinAt)
      (fun r _ => he r)

lemma tangent_limit {X : ℕ → Pt} {H : ℕ → ℝ} {x : Pt}
    (hs : ContDiff ℝ ∞ f) (hx : Tendsto X atTop (𝓝 x))
    (hh : Tendsto H atTop (𝓝[>] 0)) (hp : ∀ n, 0 < H n) (z : Pt) :
    Tendsto (fun n => (f (move (X n) (H n) z)-f (X n))/H n) atTop
      (𝓝 (fderiv ℝ f x z)) := by
  choose r hr he using fun n => increment hs (X n) z (hp n)
  have ha : Tendsto r atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hh.mono_right nhdsWithin_le_nhds)
      (fun n => (hr n).1.le) (fun n => (hr n).2.le)
  have ht : Tendsto (fun n => move (X n) (r n) z) atTop (𝓝 x) := by
    simpa [move] using hx.add (ha.smul_const z)
  have hc := (hs.continuous_fderiv (by simp)).clm_apply (continuous_const (y:=z))
  exact (hc.continuousAt.tendsto.comp ht).congr he

end Tangential.Wall.Blowup
