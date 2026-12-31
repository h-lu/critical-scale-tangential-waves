module
public import Proofs.Weak.Product

/-! Smooth partitions adapting compactly supported tests on the covering
plane to tests on the periodic quotient. -/
@[expose] public noncomputable section
namespace Tangential
open Set MeasureTheory Filter
open scoped Topology ContDiff

def compactLine (p : Line) := ContDiff ℝ ∞ p ∧ HasCompactSupport p
def testZ (t : Option ℝ) (p : Line) := ContDiff ℝ ∞ p ∧ match t with
  | none => HasCompactSupport p
  | some T => Function.Periodic p T

def ramp (T : ℝ) : Line := fun x => Real.smoothTransition (2*x/T-1/2)
def patch (T : ℝ) : Line := fun x => ramp T (x+T)-ramp T x
def wrap (t : Option ℝ) (p : Line) : Line :=
  match t with
  | none => p
  | some T => patch T * p

variable {T : ℝ} {p q : Line} {f : Field} {t : Option ℝ}

lemma ramp_reg (T : ℝ) : ContDiff ℝ ∞ (ramp T) :=
  Real.smoothTransition.contDiff.comp
    (((contDiff_const.mul contDiff_id).div_const _).sub contDiff_const)

lemma patch_reg (T : ℝ) : ContDiff ℝ ∞ (patch T) :=
  ((ramp_reg T).comp (contDiff_id.add contDiff_const)).sub (ramp_reg T)

lemma ramp_left (ht : 0 < T) {x : ℝ} (h : x ≤ T/4) : ramp T x = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  rw [sub_nonpos,div_le_iff₀ ht]
  linarith

lemma ramp_right (ht : 0 < T) {x : ℝ} (h : 3*T/4 ≤ x) : ramp T x = 1 := by
  apply Real.smoothTransition.one_of_one_le
  rw [le_sub_iff_add_le,le_div_iff₀ ht]
  linarith

lemma patch_zero (ht : 0 < T) {x : ℝ} (h : x ∉ Ioc (-T) T) :
    patch T =ᶠ[𝓝 x] 0 := by
  by_cases h1 : x ≤ -T
  · filter_upwards [gt_mem_nhds (show x < -3*T/4 by linarith)] with y hy
    exact sub_eq_zero.mpr ((ramp_left ht (x := y+T) (by linarith)).trans
      (ramp_left ht (by linarith)).symm)
  have h2 : T < x := lt_of_not_ge (fun h2 => h ⟨not_le.mp h1,h2⟩)
  filter_upwards [lt_mem_nhds (show 3*T/4 < x by linarith)] with y hy
  exact sub_eq_zero.mpr ((ramp_right ht (x := y+T) (by linarith)).trans (ramp_right ht hy.le).symm)

lemma patch_compact (ht : 0 < T) : HasCompactSupport (patch T) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -T) (b := T))
  intro x hx
  exact Ioc_subset_Icc_self (by_contra fun hn => hx (patch_zero ht hn).eq_of_nhds)

lemma wrap_compact (hp : testZ t p) (ha : Allowed t f) : compactLine (wrap t p) := by
  cases t with
  | none => exact hp
  | some T => exact ⟨(patch_reg T).mul hp.1,(patch_compact ha.1).mul_right⟩

def folds (T : ℝ) (p q : Line) :=
  (∀ z ∉ Ioc (-T) T, p z = 0) ∧ ∀ z ∈ Ioo 0 T, p (z-T)+p z = q z

lemma patch_sum (ht : 0 < T) {x : ℝ} (hx : x ∈ Ioo 0 T) :
    patch T (x-T)+patch T x = 1 := by
  unfold patch
  rw [sub_add_cancel,ramp_left ht (x := x-T) (by linarith [hx.2]),
    ramp_right ht (x := x+T) (by linarith [hx.1])]
  ring

lemma wrap_folds (ht : 0 < T) (hp : testZ (some T) p) :
    folds T (wrap (some T) p) p ∧ folds T (deriv (wrap (some T) p)) (deriv p) := by
  have h0 (z) (hz : z ∉ Ioc (-T) T) : wrap (some T) p =ᶠ[𝓝 z] 0 := by
    filter_upwards [patch_zero ht hz] with y hy
    simp only [wrap,Pi.mul_apply,hy,Pi.zero_apply,zero_mul]
  have h1 (z) (hz : z ∈ Ioo 0 T) : wrap (some T) p (z-T)+wrap (some T) p z = p z := by
    have hper : Function.Periodic p T := hp.2
    simp only [wrap,Pi.mul_apply,hper.sub_eq z,← add_mul,patch_sum ht hz,one_mul]
  refine ⟨⟨fun z hz => (h0 z hz).eq_of_nhds,h1⟩,fun z hz => ?_,fun z hz => ?_⟩
  · rw [(h0 z hz).deriv_eq]; simp
  · have hd := ((patch_reg T).mul hp.1).differentiable (by simp)
    have he : (fun y => wrap (some T) p (y-T)+wrap (some T) p y) =ᶠ[𝓝 z] p := by
      filter_upwards [isOpen_Ioo.mem_nhds hz] with y hy using h1 _ hy
    have hh := (((hd (z-T)).hasDerivAt.comp z ((hasDerivAt_id' _).sub_const T)).add
      (hd z).hasDerivAt).deriv
    rw [mul_one] at hh
    exact hh.symm.trans he.deriv_eq

end Tangential

