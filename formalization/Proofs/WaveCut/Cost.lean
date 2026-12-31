module
public import Proofs.WaveCut.Angle

/-! Pointwise form comparison by dropping the other square in a normal rotation. -/
@[expose] public noncomputable section
namespace Tangential.WaveCut
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild CylPath CylStrip TubeMeasure WaveTube WaveTrial

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {M V f u v w F G : Field} {C B D T L R e ε l μ γ : ℝ} {p : Pt} {i j : ℕ}

variable {k : ℕ} {m θ : ℝ}


def cost (M V : Field) (l : ℝ) (u : Field) (x : Pt) :=
  dx u x ^ 2 + dy u x ^ 2 / M x ^ 2 + (V x - l) * u x ^ 2

lemma rotation (a b t q : ℝ) :
    (-sin t*q*a + cos t*b)^2 ≤ b^2 + q^2*a^2 := by
  have he := sin_sq_add_cos_sq t
  have hi := sq_nonneg (cos t*q*a + sin t*b)
  linear_combination hi + (b^2+q^2*a^2)*he

lemma cost_bound (v q a b c θ l m e : ℝ)
    (hs : e ≤ m-l) (hd : q^2 ≤ sin θ^2 + e)
    (hv : 1 ≤ v-m ∨ θ = 0) :
    (-sin θ*q*a + cos θ*b)^2 + (cos θ*c)^2 / r^2 + (v-m)*(cos θ*a)^2 ≤
      b^2 + c^2 / r^2 + (v-l)*a^2 := by
  have hp : sin θ ^ 2 ≤ (v-m)*sin θ^2 := by
    rcases hv with hv|rfl
    · exact le_mul_of_one_le_left (sq_nonneg _) hv
    simp
  have hm : q^2 + (v-m) * cos θ^2 ≤ v-l := by
    have he := congrArg ((v-m) * ·) (sin_sq_add_cos_sq θ)
    linarith only [hs,hd,hp,he]
  have hh : (cos θ*c)^2 / r^2 ≤ c^2/r^2 := by
    rw [mul_pow]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (sq_nonneg _)
      (by linarith only [sin_sq_add_cos_sq θ,sq_nonneg (sin θ)])) (sq_nonneg _)
  linarith only [rotation a b θ q,hh,mul_le_mul_of_nonneg_right hm (sq_nonneg a)]

lemma dx_cut (k : ℕ) (h : ℝ) (hf : DifferentiableAt ℝ f x) :
    dx (window k h * f) x =
    -sin (angle k h x.1)*deriv (angle k h) x.1*f x + cos (angle k h x.1)*dx f x := by
  have hc := ((angle_smooth k h).differentiable (by simp) x.1).hasDerivAt.cos
  have hd := hf.hasFDerivAt.comp_hasDerivAt x.1
    ((hasDerivAt_id' x.1).prodMk (hasDerivAt_const x.1 x.2))
  rw [dx_eq hf]
  exact (hc.mul hd).deriv

lemma dy_cut (k : ℕ) (h : ℝ) (f : Field) (x : Pt) :
    dy (window k h * f) x = cos (angle k h x.1)*dy f x :=
  by unfold dy window; simp only [Pi.mul_apply,deriv_const_mul_field]

structure Budget (k : ℕ) (h l m : ℝ) : Prop where
  inc : l ≤ m
  cap : m ≤ 1
  loss : ∀ s : ℝ, deriv (angle k h) s ^ 2 ≤ sin (angle k h s)^2 + (m-l)

lemma budgets (k : ℕ) : ∃ C > 0, ∀ h : ℝ, 0 < h →
    ∀ l m, C*h^(k+1) ≤ m-l → m ≤ 1 → Budget k h l m := by
  obtain ⟨C,hC,hb⟩ := angle_bound k
  exact ⟨C,hC,fun h hh l m hm hc =>
    ⟨sub_nonneg.mp ((show 0 ≤ C*h^(k+1) by positivity).trans hm),hc,
      fun s => (hb h hh s).trans (add_le_add_right hm _)⟩⟩

lemma compare (hm : Budget k h l m) (hf : DifferentiableAt ℝ f x)
    (hv : 1/8 ≤ |√h*x.1| → 2 ≤ V x) (M : Field) :
    cost M V m (window k h*f) x ≤ cost M V l f x := by
  unfold cost
  rw [dx_cut k h hf,dy_cut,Pi.mul_apply]
  apply cost_bound _ _ _ _ _ _ _ _ _ le_rfl (hm.loss x.1)
  rcases le_total (1/8) |√h*x.1| with he|he
  · left; linarith only [hv he,hm.cap]
  exact Or.inr (angle_inner k he)

lemma nonneg_cost (hv : l ≤ V x) (M u : Field) : 0 ≤ cost M V l u x :=
  add_nonneg (add_nonneg (sq_nonneg _) (div_nonneg (sq_nonneg _) (sq_nonneg _)))
    (mul_nonneg (sub_nonneg.mpr hv) (sq_nonneg _))

lemma zero_cost (hz : f =ᶠ[𝓝 x] fun _ => 0) (M V : Field) (l : ℝ) : cost M V l f x = 0 := by
  obtain ⟨ha,hb,hc⟩ := zero_jet hz
  simp [cost,ha,hb,hc]

end Tangential.WaveCut
