module
public import Proofs.Mixture.Scaling

/-! The normalized deficit equation gives two exact ordinary equations
at the axis. Their comparison uses an unnormalized linear combination
of two moments, even if the central height tends to zero. -/
@[expose] public noncomputable section
namespace Tangential.Mixture
open Set
open scoped ContDiff
variable {c : Cells} {w : Field} {n : ℕ}

def data (w : Field) (n : ℕ) : Line := fun z => radial^[n] w (0,z)

lemma data_eq (w : Field) (n : ℕ) (z : ℝ) :
    data w n z = Gamma^[n] (fun s => w (s,z)) 0 := congrFun (radial_section w n z) 0

lemma data_smooth (h : Axial w) (n : ℕ) : ContDiff ℝ ∞ (data w n) :=
  (h.iter n).smooth.comp (contDiff_const.prodMk contDiff_id)

lemma data_lap (h : Axial w) (n : ℕ) (z : ℝ) :
    deriv (deriv (data w n)) z = radial^[n] (lap w) (0,z) + (2*n+1:ℝ)*data w (n+1) z := by
  change dy (dy (radial^[n] w)) (0,z) = _
  rw [h.iter_lap,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,lap,Pi.add_apply,
    data,Function.iterate_succ_apply',radial_zero]
  ring

variable (hw : c.NormalizedDeficit w) (hc : c.Lines)
include hw hc

lemma data_bounded (n : ℕ) : BoundedField (liftLine (data w n)) := by
  obtain ⟨B,hB,h⟩ := Radial.rapid_iter (hw.axial hc) (hw.higher hc) n 1 one_pos
  exact ⟨B,fun x _ => by simpa only [liftLine,data,mul_zero,Real.exp_zero,mul_one] using h 0 le_rfl x.1⟩

lemma axis_zero (z : ℝ) :
    deriv (deriv (data w 0)) z = (1-data w 0 z)*data w 0 z+data w 1 z := by
  rw [data_lap (hw.axial hc),Function.iterate_zero_apply,hw.equation,
    Pi.mul_apply,Pi.sub_apply,liftLine,hc.V_zero]
  change _ = (1-w (0,z))*w (0,z) + radial w (0,z)
  simp only [data,zero_add,Function.iterate_one,Nat.cast_zero]
  ring

lemma axis_one (z : ℝ) :
    deriv (deriv (data w 1)) z =
      (1-2*data w 0 z)*data w 1 z+3*data w 2 z-data w 0 z/2 := by
  have ha := hw.axial hc
  have hv : Axial (liftLine c.V) := hc.V_even
  have he : Gamma c.V 0 = -1/2 := hc.V_m₁
  rw [data_lap ha,Function.iterate_one,hw.equation,radial_mul ha (hv.sub ha),
    radial_sub hv ha,radial_line]
  simp only [Pi.add_apply,Pi.mul_apply,Pi.sub_apply,liftLine,he,hc.V_zero,data,
    Function.iterate_one,Function.iterate_zero_apply,Nat.cast_one]
  ring

lemma axis_variance (z p : ℝ) :
    2*p*data w 1 z-p^2*data w 0 z ≤ data w 2 z := by
  obtain ⟨μ,h⟩ := hw.moments hc z
  have hh := h.quad 0 (p^2) (-2*p) 1 (fun t => by
    convert sq_nonneg (t-p) using 1
    ring)
  change 0 ≤ p^2 * w (0,z) + -2*p*Gamma (fun s => w (s,z)) 0 +
    1*Gamma^[2] (fun s => w (s,z)) 0 at hh
  rw [data_eq,data_eq,data_eq,Function.iterate_zero_apply,Function.iterate_one]
  linarith only [hh]


omit hw hc in
lemma combination {m g r p : ℝ} (hm : 0 ≤ m) (hp : 0 ≤ p)
    (hb : m ≤ 2*p) (hroot : 0 ≤ 2*p^2-m*p-1/2)
    (hvar : 2*p*g-p^2*m ≤ r) (hd : 0 ≤ g-p*m) :
    g-p*m ≤ ((1-2*m)*g+3*r-m/2) - p*((1-m)*m+g) := by
  have h1 : 0 ≤ 5*p-2*m := by linarith only [hb,hp]
  linarith only [hvar,mul_nonneg h1 hd,mul_nonneg hroot hm]

theorem axis_compare {p : ℝ} (hp : 0 ≤ p)
    (hb : ∀ z, data w 0 z ≤ 2*p)
    (hr : ∀ z, 0 ≤ 2*p^2-data w 0 z*p-1/2) (z : ℝ) :
    data w 1 z ≤ p*data w 0 z := by
  let g := liftLine (data w 1)
  let m := liftLine (data w 0)
  have hg := c2 (contDiff_line (data_smooth (hw.axial hc) 1))
  have hm : ContDiff ℝ 2 (p • m) := (c2 (contDiff_line
    (data_smooth (hw.axial hc) 0))).const_smul p
  have hb' : BoundedField (p • m) := by
    obtain ⟨B,hB⟩ := data_bounded hw hc 0
    refine ⟨|p| * B,fun x _ => ?_⟩
    rw [Pi.smul_apply,smul_eq_mul,abs_mul]
    exact mul_le_mul_of_nonneg_left (hB x trivial) (abs_nonneg _)
  have he : ∀ x, (g-p • m) x ≤ 0 := by
    refine plane_nonpos (hg.sub hm) ((data_bounded hw hc 1).sub hb') ?_
    intro a ha
    refine ⟨a,ha,fun x hx => hx.trans ?_⟩
    rw [lap_sub hg.contDiffAt hm.contDiffAt,lap_smul,lap_line,Pi.smul_apply,smul_eq_mul]
    unfold m
    rw [lap_line,liftLine,liftLine,axis_one hw hc,axis_zero hw hc]
    exact combination (hw.nonneg (0,x.1)) hp (hb _) (hr _) (axis_variance hw hc x.1 p)
      (ha.le.trans hx)
  exact sub_nonpos.mp (he (z,0))

def peak (w : Field) := supAbs univ w
def root (M : ℝ) := (M+Real.sqrt (M^2+4))/4

omit hw hc in
lemma root_props {M : ℝ} (h : 0 ≤ M) :
    0 < root M ∧ M ≤ 2*root M ∧ 2*(root M)^2-M*root M-1/2 = 0 := by
  have he := Real.sq_sqrt (by positivity : 0 ≤ M^2+4)
  have hp := Real.sqrt_pos.mpr (by positivity : 0 < M^2+4)
  unfold root
  exact ⟨by positivity,by nlinarith [Real.le_sqrt_of_sq_le (by linarith : M^2 ≤ M^2+4)],
    by linarith⟩

omit hc in
lemma le_peak (x : Pt) : w x ≤ peak w := (le_abs_self _).trans (hw.1.le_sup x)
omit hc in
lemma peak_nonneg : 0 ≤ peak w := (hw.nonneg 0).trans (le_peak hw 0)

theorem axis_bound (z : ℝ) : data w 1 z ≤ root (peak w) * data w 0 z := by
  obtain ⟨hp,hb,he⟩ := root_props (peak_nonneg hw)
  refine axis_compare hw hc hp.le (fun y => (le_peak hw (0,y)).trans hb) ?_ z
  intro y
  have hh : data w 0 y ≤ peak w := le_peak hw (0,y)
  linarith only [he,mul_le_mul_of_nonneg_right hh hp.le]

end Tangential.Mixture
