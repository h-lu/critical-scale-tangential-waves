module
public import Proofs.IndexDir.Smooth

/-! One-dimensional smooth cutoffs whose gradient error can be paid entirely out of a mass term. -/
@[expose] public noncomputable section
namespace Tangential.IndexCut
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild Ends IndexDir

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {u v f W U Y : Field} {i j m : ℕ} {C B T M K R l ε : ℝ} {χ ζ : Line}

structure Window (a b r C : ℝ) (χ : Line) : Prop where
  reg : ContDiff ℝ ∞ χ
  off : ∀ s ∉ Ioo a b, χ =ᶠ[𝓝 s] 0
  one : ∀ s ∈ Icc (a+r) (b-r), χ =ᶠ[𝓝 s] 1
  sq : ∀ s, χ s ^ 2 ≤ 1
  cost : ∀ s u v, (χ s*u + deriv χ s*v)^2 ≤ u^2 + C * v^2

lemma estimate {p q D : ℝ} (hp : p ∈ Icc (0:ℝ) 1) (hq : |q| ≤ D) (u v : ℝ) :
    ((1-p^2)*u + 2*p*q*v)^2 ≤ u^2 + (2*D)^2*v^2 := by
  have ht : 0 ≤ 1-p^2 := by nlinarith [hp.1,hp.2]
  have hd := sq_le_sq.mpr (hq.trans (le_abs_self D))
  have he := mul_nonneg ht (sq_nonneg (p*u-2*q*v))
  linarith only [he,sq_nonneg (p*u),mul_le_mul_of_nonneg_right hd (sq_nonneg v)]

def fade (a b r : ℝ) : Line := fun s => 2-ramp r (s-a)-ramp r (b-s)

lemma window (h : ∀ e, 0 < e → ∀ y, |deriv (ramp e) y| ≤ B/e)
    (hr : 0 < r) (hab : a+2*r ≤ b) :
    Window a b r ((4*B/r)^2) (fun s => 1 - (fade a b r s)^2) := by
  have hc := ramp_reg r
  have hp : ContDiff ℝ ∞ (fade a b r) :=
    (contDiff_const.sub (hc.comp (contDiff_id.sub contDiff_const))).sub
      (hc.comp (contDiff_const.sub contDiff_id))
  have hb (s : ℝ) : fade a b r s ∈ Icc (0:ℝ) 1 := by
    have h₁ (y : ℝ) : 0 ≤ ramp r y := Real.smoothTransition.nonneg _
    have h₂ (y : ℝ) : ramp r y ≤ 1 := Real.smoothTransition.le_one _
    unfold fade
    constructor
    · linarith [h₂ (s-a),h₂ (b-s)]
    rcases le_or_gt (3*r/4) (s-a) with ha|ha
    · rw [ramp_right hr ha]
      linarith [h₁ (b-s)]
    rw [ramp_right hr (show 3*r/4 ≤ b-s by linarith)]
    linarith [h₁ (s-a)]
  refine ⟨contDiff_const.sub (hp.pow 2),?_,?_,?_,?_⟩
  · intro s hs
    rcases le_or_gt s a with h₁|h₁
    · filter_upwards [gt_mem_nhds (show s < a+r/4 by linarith)] with z hz
      simp only [fade,Pi.zero_apply,ramp_left hr (show z-a ≤ r/4 by linarith),
        ramp_right hr (show 3*r/4 ≤ b-z by linarith)]
      norm_num
    have h₂ : b ≤ s := le_of_not_gt (fun h₂ => hs ⟨h₁,h₂⟩)
    filter_upwards [lt_mem_nhds (show b-r/4 < s by linarith)] with z hz
    simp only [fade,Pi.zero_apply,ramp_left hr (show b-z ≤ r/4 by linarith),
      ramp_right hr (show 3*r/4 ≤ z-a by linarith)]
    norm_num
  · intro s hs
    filter_upwards [lt_mem_nhds (show a+3*r/4 < s by linarith [hs.1]),
      gt_mem_nhds (show s < b-3*r/4 by linarith [hs.2])] with z hz hz'
    simp only [fade,Pi.one_apply,ramp_right hr (show 3*r/4 ≤ z-a by linarith),
      ramp_right hr (show 3*r/4 ≤ b-z by linarith)]
    norm_num
  · intro s
    have h₀ : (fade a b r s)^2 ≤ 1 := by nlinarith [(hb s).1,(hb s).2]
    nlinarith [sq_nonneg (fade a b r s)]
  intro s u v
  let q := deriv (ramp r) (s-a) - deriv (ramp r) (b-s)
  have hq : |q| ≤ 2*B/r := (abs_sub _ _).trans
    ((add_le_add (h r hr _) (h r hr _)).trans_eq (by ring))
  have hd := hc.differentiable (by simp)
  have hj : HasDerivAt (fade a b r) (-q) s := by
    have h₁ := ((hd (s-a)).hasDerivAt.comp s ((hasDerivAt_id' s).sub_const a)).const_sub 2
    have h₂ := (hd (b-s)).hasDerivAt.comp s ((hasDerivAt_id' s).const_sub b)
    convert h₁.sub h₂ using 1
    · rfl
    unfold q
    ring
  have he : deriv (fun s => 1-(fade a b r s)^2) s = 2*fade a b r s*q := by
    convert ((hj.pow 2).const_sub 1).deriv using 1
    norm_num
  rw [he,show 4*B/r = 2*(2*B/r) by ring]
  exact estimate (hb s) hq _ _


lemma Window.value (h : Window a b r C χ) (hs : s ∈ Icc (a+r) (b-r)) :
    χ s = 1 ∧ deriv χ s = 0 := by
  have hh := h.one _ hs
  exact ⟨hh.eq_of_nhds,by rw [hh.deriv_eq]; simp⟩

lemma Window.compact (h : Window a b r C χ) : HasCompactSupport χ := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a:=a) (b:=b)) ?_
  exact fun s hs => Ioo_subset_Icc_self (by_contra fun hn => hs (h.off s hn).eq_of_nhds)

lemma normal (hδ : 0 < δ) (M : ℝ) :
    ∃ R > M, 0 < R ∧ ∃ χ, Window (-(2*R)) (2*R) R δ χ := by
  obtain ⟨B,_,hb⟩ := ramp_bound
  have ht : Tendsto (fun R : ℝ => (4*B/R)^2) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x:=4*B)).div_atTop
      (show Tendsto (fun R : ℝ => R) atTop atTop from tendsto_id)).pow 2
  obtain ⟨R,hr,hR,hd⟩ := ((eventually_gt_atTop M).and
    ((eventually_gt_atTop 0).and (ht.eventually (gt_mem_nhds hδ)))).exists
  have hw := window (a:=-(2*R)) (b:=2*R) hb hR (by linarith)
  exact ⟨R,hr,hR,_,hw.reg,hw.off,hw.one,hw.sq,fun s u v => (hw.cost s u v).trans
    (add_le_add_right (mul_le_mul_of_nonneg_right hd.le (sq_nonneg v)) _)⟩

lemma tangent (hl : 0 < l) (ht : 2*l ≤ T) :
    ∃ C ≥ 0, ∃ χ, Window 0 T l C χ := by
  obtain ⟨B,_,hb⟩ := ramp_bound
  exact ⟨_,sq_nonneg _,_,window hb hl (by linarith)⟩

end Tangential.IndexCut
