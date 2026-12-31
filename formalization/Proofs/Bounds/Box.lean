module
public import Proofs.Plane.Transform

/-! An elementary local integral test on the plane. The test weight and
its normal derivative both vanish on the boundary of the square. -/
@[expose] public noncomputable section
namespace Tangential
open Set MeasureTheory
open scoped ContDiff Topology
namespace Box

def seg (r : ℝ) := Icc (-r) r
def rect (r : ℝ) := seg r ×ˢ seg r

lemma mem_seg {x r : ℝ} : x ∈ seg r ↔ |x| ≤ r := abs_le.symm
lemma compact (r : ℝ) : IsCompact (rect r) := isCompact_Icc.prod isCompact_Icc
lemma measurable (r : ℝ) : MeasurableSet (rect r) := (compact r).measurableSet
lemma integrable {f : Field} (hf : Continuous f) (r : ℝ) : IntegrableOn f (rect r) :=
  hf.continuousOn.integrableOn_compact (compact r)

lemma fubini {f : Field} (hf : Continuous f) (r : ℝ) :
    ∫ x in rect r, f x = ∫ s in seg r, ∫ t in seg r, f (s,t) :=
  setIntegral_prod (μ := volume) (ν := volume) _ (integrable hf r)

lemma swap (f : Field) (r : ℝ) :
    ∫ x in rect r, swapField f x = ∫ x in rect r, f x :=
  setIntegral_prod_swap (μ := volume) (ν := volume) (seg r) (seg r) f

lemma const {r : ℝ} (hr : 0 ≤ r) (a : ℝ) :
    ∫ _ in rect r, a = (2*r)^2*a := by
  rw [fubini (f := fun _ => a) continuous_const]
  simp only [seg,setIntegral_const,Real.volume_real_Icc,smul_eq_mul,
    max_eq_left (show 0 ≤ r - -r by linarith)]
  ring

def q (s : ℝ) := (1-s^2)^2
def q' (s : ℝ) := -4*s*(1-s^2)
def q₂ (s : ℝ) := 12*s^2-4
def weight (x : Pt) := q x.1 * q x.2
def curv (x : Pt) := q₂ x.1*q x.2 + q x.1*q₂ x.2

lemma d_q (s : ℝ) : HasDerivAt q (q' s) s := by
  unfold q q'
  convert ((((hasDerivAt_id' s).pow 2).const_sub 1).pow 2) using 1
  simp only [Pi.pow_apply]; ring

lemma d_q' (s : ℝ) : HasDerivAt q' (q₂ s) s := by
  unfold q' q₂
  convert ((hasDerivAt_id' s).const_mul (-4)).mul
    (((hasDerivAt_id' s).pow 2).const_sub 1) using 1
  simp only [Pi.pow_apply]; ring

lemma q_pos (s : ℝ) : 0 ≤ q s := sq_nonneg _
lemma q_le {s : ℝ} (h : s ∈ seg 1) : q s ≤ 1 := by
  unfold q
  have h' : s^2 ≤ 1 := by nlinarith [h.1,h.2]
  nlinarith [sq_nonneg s]
lemma q_low {s : ℝ} (h : |s| ≤ 1/2) : 1/4 ≤ q s := by
  unfold q
  have h' : s^2 ≤ 1/4 := by nlinarith [(abs_le.mp h).1,(abs_le.mp h).2]
  nlinarith [sq_nonneg (1/2-s^2)]
lemma q_curv (s : ℝ) : -9*q s ≤ q₂ s := by
  unfold q q₂
  nlinarith [sq_nonneg (3*s^2-1)]

lemma cont_weight : Continuous weight := by unfold weight q; fun_prop
lemma cont_curv : Continuous curv := by unfold curv q q₂; fun_prop
lemma weight_pos (x : Pt) : 0 ≤ weight x := mul_nonneg (q_pos _) (q_pos _)
lemma weight_le {x : Pt} (h : x ∈ rect 1) : weight x ≤ 1 :=
  (mul_le_of_le_one_right (q_pos _) (q_le h.2)).trans (q_le h.1)
lemma curv_lower (x : Pt) : -18*weight x ≤ curv x := by
  unfold weight curv
  linarith [mul_le_mul_of_nonneg_right (q_curv x.1) (q_pos x.2),
    mul_le_mul_of_nonneg_left (q_curv x.2) (q_pos x.1)]

lemma cq : Continuous q := by unfold q; fun_prop
lemma cq₂ : Continuous q₂ := by unfold q₂; fun_prop

lemma product {f g : Field} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => f x * g x) := hf.mul hg

variable {f : Field}

lemma y_identity (hf : ContDiff ℝ 2 f) (s : ℝ) :
    ∫ t in seg 1, q t * dy (dy f) (s,t) = ∫ t in seg 1, q₂ t * f (s,t) := by
  let F : Line := fun t => q t * dy f (s,t) - q' t * f (s,t)
  let G : Line := fun t => q t * dy (dy f) (s,t)
  let H : Line := fun t => q₂ t * f (s,t)
  have hg : Continuous G := cq.mul ((cont_ddy hf).comp (continuous_const.prodMk continuous_id))
  have hh : Continuous H := cq₂.mul (hf.continuous.comp (continuous_const.prodMk continuous_id))
  have hd (t : ℝ) : HasDerivAt F (G t - H t) t := by
    have h1 := slice_y (hf.differentiable (by decide)) (s,t)
    have h2 := slice_y (diff_dy hf) (s,t)
    convert ((d_q t).mul h2).sub ((d_q' t).mul h1) using 1
    unfold G H
    dsimp; ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := -1) (b := 1) (f' := fun t => G t - H t) (fun t _ => hd t)
    ((hg.sub hh).intervalIntegrable _ _)
  rw [intervalIntegral.integral_of_le (by norm_num),← integral_Icc_eq_integral_Ioc,
    integral_sub (hg.continuousOn.integrableOn_compact isCompact_Icc)
      (hh.continuousOn.integrableOn_compact isCompact_Icc)] at h
  exact sub_eq_zero.mp (h.trans (by norm_num [F,q,q']))

lemma y_ibp (hf : ContDiff ℝ 2 f) :
    ∫ x in rect 1, weight x * dy (dy f) x = ∫ x in rect 1, (q x.1*q₂ x.2)*f x := by
  rw [fubini (product cont_weight (cont_ddy hf)),
    fubini (show Continuous (fun x : Pt => (q x.1*q₂ x.2)*f x) from
      (product (product (cq.comp continuous_fst) (cq₂.comp continuous_snd)) hf.continuous))]
  apply integral_congr_ae
  filter_upwards with s
  simp only [weight,mul_assoc,integral_const_mul,y_identity hf]

lemma x_ibp (hf : ContDiff ℝ 2 f) :
    ∫ x in rect 1, weight x * dx (dx f) x = ∫ x in rect 1, (q₂ x.1*q x.2)*f x := by
  rw [← swap (fun x => weight x * dx (dx f) x),
    ← swap (fun x => (q₂ x.1*q x.2)*f x)]
  have hy := y_ibp (smooth_swap hf)
  simp only [dy_swap,swapField,weight] at hy ⊢
  simpa only [mul_comm] using hy

lemma ibp (hf : ContDiff ℝ 2 f) :
    ∫ x in rect 1, weight x * lap f x = ∫ x in rect 1, curv x*f x := by
  have hc := hf.continuous
  have h1 : Continuous (fun x : Pt => q₂ x.1*q x.2*f x) := 
    product (product (cq₂.comp continuous_fst) (cq.comp continuous_snd)) hc
  have h2 : Continuous (fun x : Pt => q x.1*q₂ x.2*f x) := 
    product (product (cq.comp continuous_fst) (cq₂.comp continuous_snd)) hc
  simp only [lap,Pi.add_apply,curv,mul_add,add_mul]
  rw [integral_add (integrable (product cont_weight (cont_ddx hf)) 1)
      (integrable (product cont_weight (cont_ddy hf)) 1),
    integral_add (integrable h1 1) (integrable h2 1),x_ibp hf,y_ibp hf]

end Box
end Tangential

