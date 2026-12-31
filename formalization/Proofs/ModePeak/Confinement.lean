module
public import Proofs.ModePeak.View

/-! Confinement at a point of normalized amplitude one from bounds in one disk. -/
@[expose] public noncomputable section
namespace Tangential.ModePeak
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection TubeSource ReflectLift ModeDecay ModeBounds
open _root_.Tangential.Geometry

variable {g : Geometry} {h c C η a b K y s M L N d : ℝ} {f r R V : Field} {p z : Pt}
  {w : Deformation.Double}

open Wall
variable (P : Layer.Patch g) {σ : ℝ}

omit P in
lemma principal_bound (u : Coefficients g h d L) (hL : 0 < L) (hk : 0 < K)
    {x : Pt} (hx : x ∈ cover g h) (t : Contact f p z K) :
    Principal g h x z f ≤ (10+4*L)*K := by
  have hx₁ := (abs_le.mp ((abs_mul _ _).trans_le
    (mul_le_mul (u.first x hx) t.second (abs_nonneg _) hL.le))).1
  have hx₂ := (abs_le.mp ((abs_mul _ _).trans_le
    (mul_le_mul (u.second x hx) t.first (abs_nonneg _) hL.le))).2
  have ht := mul_le_mul_of_nonneg_left t.normal (sq_nonneg (factor g h x))
  have hu := mul_le_mul_of_nonneg_right (u.upper x hx) (show 0 ≤ 2*K by positivity)
  unfold Principal
  linarith only [t.tangent,hx₁,hx₂,ht,hu]

def radius (c C d L K M : ℝ) := 1 + ((4*M+(10+4*L)*K)/d + C)/c

lemma confined (hh : 0 < h) (hc : 0 < c) (hd : 0 < d) (hL : 0 < L) (hk : 0 < K)
    (hM : 0 < M) (u : Coefficients g h d L) (hv : Walls g h V c C)
    (hf : ContDiffOn ℝ ∞ f g.closed)
    (hp : view P h σ f p = 1)
    (hb : ∀ z, rad2 p z ≤ 1 → point h z ∈ cover g h ∧ view P h σ f z ≤ K ∧
      |σ * TubeLap.op h V f (chart g h (point h z))| ≤ M) :
    |p.1| ≤ radius c C d L K M := by
  obtain ⟨z,t⟩ := contact (view_smooth P hf h σ) hp hk (fun z hz => (hb z hz).2.1)
  obtain ⟨hz,_,hs⟩ := hb z t.disk
  let x := chart g h (point h z)
  have h₁ := principal_bound u hL hk hz t
  have h₂ := (mul_le_mul_of_nonneg_left ((abs_le.mp hs).2)
    (sq_nonneg (factor g h (point h z)))).trans
      (mul_le_mul_of_nonneg_right (u.upper _ hz) hM.le)
  have hx : d * V x ≤ 4*M+(10+4*L)*K := by
    by_cases hpos : 0 ≤ V x
    · apply (mul_le_mul_of_nonneg_right (u.lower _ hz) hpos).trans
      apply (mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_right hpos t.large) (sq_nonneg _)).trans
      rw [show x = _ from rfl,equation P hf hz]
      exact add_le_add h₂ h₁
    exact (mul_nonpos_of_nonneg_of_nonpos hd.le (le_of_not_ge hpos)).trans (by positivity)
  have hl : c*|z.1| - C ≤ V x := by
    have ha := hv.lower x (zone_subset P.geo (maps P.geo hz))
    rw [show g.distCurve x = |h*z.1| from distance P.geo hz,abs_mul,abs_of_pos hh,
      ← mul_assoc,mul_right_comm,mul_div_cancel_right₀ _ hh.ne'] at ha
    exact ha
  have hf' := (le_div_iff₀' hd).mpr hx
  have he : |z.1| ≤ ((4*M+(10+4*L)*K)/d+C)/c :=
    (le_div_iff₀' hc).mpr (sub_le_iff_le_add.mp (hl.trans hf'))
  have ht := (coordinates t.disk).1
  unfold radius
  linarith only [he,ht,abs_sub_abs_le_abs_sub p.1 z.1,abs_sub_comm p.1 z.1]

end Tangential.ModePeak
