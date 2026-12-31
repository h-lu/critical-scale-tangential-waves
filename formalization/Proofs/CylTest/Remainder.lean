module
public import Proofs.CylTest.Signs

/-! Vanishing of the two observations of any limiting column combination. -/
@[expose] public noncomputable section
namespace Tangential.CylTest
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild CylStrip CylPath CylColumns CylSize CylReturn CylNear Wall.Blowup

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {M V f u : Field} {B C D T L R l e ε : ℝ} {v k : Pt} {φ ψ : Line}
    {q : ℕ → Section d B R} {α : ℝ}

variable (w : Section d B R)


def rest (a b : ℝ) := w.f - (a • col w er + b • col w et)

lemma rest_reg (a b : ℝ) : Smooth (length w) (rest w a b) := by
  refine ⟨w.smooth.reg.sub (((col_reg w er).reg.const_smul a).add
    ((col_reg w et).reg.const_smul b)),?_⟩
  funext x
  exact congrArg₂ (·-·) (congrFun w.smooth.per x) (congrArg₂ (·+·)
    (congrArg (a • ·) (congrFun (col_reg w er).per x))
    (congrArg (b • ·) (congrFun (col_reg w et).per x)))

lemma rest_bound (a b : ℝ) (x : Pt) : |rest w a b x| ≤ 2 + (|a| * B + |b| * B) := by
  simp only [rest,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  refine (abs_sub _ _).trans (add_le_add (w.sup _) ((abs_add_le ..).trans ?_))
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left ((col_b w (v:=er) (.inl rfl)).sup x) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left ((col_b w (v:=et) (.inr rfl)).sup x) (abs_nonneg _))

lemma rest_measure (hv : v = er ∨ v = et) (a b : ℝ) :
    obs w v w.f - obs w v (rest w a b) =
      a * obs w v (col w er) + b * obs w v (col w et) := by
  have hi := test_int w hv w.smooth.reg.continuous w.sup
  have h₁ := (test_int w hv (col_reg w er).reg.continuous (col_b w (.inl rfl)).sup).const_mul a
  have h₂ := (test_int w hv (col_reg w et).reg.continuous (col_b w (.inr rfl)).sup).const_mul b
  have he : test w v*rest w a b = test w v*w.f -
      ((fun x => a * (test w v*col w er) x) + fun x => b * (test w v*col w et) x) := by
    ext x
    simp only [rest,Pi.sub_apply,Pi.mul_apply,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
    ring
  have h₃ := integral_sub' hi (h₁.add h₂)
  rw [← he,integral_add' h₁ h₂] at h₃
  simp only [Pi.mul_apply,integral_const_mul] at h₃
  simp only [obs,pair]
  linarith only [h₃]

lemma vanishing (H : Limit q s ρ y I α)
    (hf : Follows (fun j => (q j).sol) (a • leadE d ρ y I α er + b • leadE d ρ y I α et))
    (hv : v = er ∨ v = et) :
    Tendsto (fun j => a * obs (q j) v (col (q j) er) + b * obs (q j) v (col (q j) et))
      atTop (𝓝 0) := by
  have ht (x : Pt) : Tendsto (fun j => (q j).localize (rest (q j) a b) x) atTop (𝓝 0) := by
    have hu := (hf.point x).sub ((((H.columns er).point x).const_mul a).add
      (((H.columns et).point x).const_mul b))
    simpa only [Section.sol,Section.localize,Function.comp_apply,rest,col,Pi.sub_apply,
      Pi.smul_apply,smul_eq_mul,Pi.add_apply,sub_self] using hu
  have hz := obs_zero hv (fun j => rest_reg (q j) a b) (fun j => rest_bound (q j) a b) ht
  have hs : Tendsto (fun j => obs (q j) v (q j).f) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun j => ?_) H.error
    rw [Real.norm_eq_abs]
    have hh := (q j).response _ (wt_cycle (q j)) v hv
    rw [wt,length,unit_size (q j).z.length,mul_one] at hh
    exact hh
  have he := hs.sub hz
  rw [sub_zero] at he
  exact he.congr fun j => rest_measure _ hv _ _

end Tangential.CylTest
