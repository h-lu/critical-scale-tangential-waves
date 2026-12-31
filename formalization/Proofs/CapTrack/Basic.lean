module
public import Proofs.CapInterp.Laplace

/-! Action and rotation estimates in the Cartesian chart, with no singularity at zero. -/
@[expose] public noncomputable section
namespace Tangential.CapTrack
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild PhasePath PhaseOrbit PhaseDisk PhaseGraph CylPath CapOrbit

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {p q : PhasePath.Point} {α β K D B C e R L ε I₁ : ℝ} {u v f w F G : Field}
    {X Y z : Pt} {i j k m : ℕ} {z₀ : ℝ → Pt} {T J η θ : ℝ}

def bound (I : ℝ) := √(2*I)
lemma bound_pos (hi : 0 < I) : 0 < bound I := by unfold bound; positivity

lemma mag_eq (Z : Pt) : mag Z = bound (action Z) := by
  simp only [bound,action,mag,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]

lemma mag_bdd (hz : action Z ≤ I₀) : mag Z ≤ bound I₀ := by
  rw [mag_eq]
  exact Real.sqrt_le_sqrt (by gcongr)

lemma spin_bound (a : ℝ) (Z : Pt) : ‖spin a Z‖ ≤ 2*‖Z‖ := by
  apply (norm_le_mag _).trans
  rw [mag_eq,spin_act,← mag_eq]
  exact mag_le_norm _

lemma spin_sub (a : ℝ) (X Y : Pt) : spin a (X-Y) = spin a X - spin a Y := by
  ext <;> simp [spin] <;> ring

lemma rot_norm (Z : Pt) : ‖rot Z‖ = ‖Z‖ := by simp [Prod.norm_def,rot,max_comm]

lemma first (hz : HasDerivAt z₀ Z t) : HasDerivAt (fun t => (z₀ t).1) Z.1 t :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hz

lemma second (hz : HasDerivAt z₀ Z t) : HasDerivAt (fun t => (z₀ t).2) Z.2 t :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hz

lemma spin_d {φ : Line} (hz : HasDerivAt z₀ Z t) (ha : HasDerivAt φ a t) :
    HasDerivAt (fun s => spin (-(φ s)) (z₀ s))
      (spin (-(φ t)) (Z - a • rot (z₀ t))) t := by
  have hx := first hz
  have hy := second hz
  have hc := ha.neg.cos
  have hs := ha.neg.sin
  convert ((hc.fun_mul hx).sub (hs.fun_mul hy)).prodMk
    ((hs.fun_mul hx).add (hc.fun_mul hy)) using 1
  · rfl
  ext <;> simp [spin,rot] <;> ring

lemma act_d (hz : HasDerivAt z₀ Z t) (a : ℝ) :
    HasDerivAt (fun s => action (z₀ s)) (dot2 (z₀ t) (Z - a • rot (z₀ t))) t := by
  have hx := first hz
  have hy := second hz
  convert ((hx.fun_mul hx).add (hy.fun_mul hy)).div_const 2 using 1
  · rfl
  simp [dot2,rot]
  ring

lemma dot_le (X Y : Pt) : |dot2 X Y| ≤ 2 * mag X * mag Y := by
  rw [dot2,two_mul,add_mul]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul (fst_le_mag _) (fst_le_mag _) (abs_nonneg _) (sqrt_nonneg _))
    (mul_le_mul (snd_le_mag _) (snd_le_mag _) (abs_nonneg _) (sqrt_nonneg _))

lemma act_lip (d : Built g c A I₀) (h : ℝ) (hz : Differentiable ℝ z₀)
    (ht : ∀ t, action (z₀ t) ≤ I₀) (he : ∀ t, mag (CapDrift.deviation d h z₀ t) ≤ e)
    (t y : ℝ) : |action (z₀ t) - action (z₀ y)| ≤ 2*bound I₀*e*|t-y| := by
  have hd (s) := act_d (hz s).hasDerivAt (d.approx.freq h (h*s) (action (z₀ s)))
  rw [← Real.norm_eq_abs,← Real.norm_eq_abs]
  refine (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun s _ => (hd s).differentiableAt) ?_ (mem_univ y) (mem_univ t)
  intro s _
  rw [(hd s).deriv,Real.norm_eq_abs]
  exact (dot_le ..).trans (mul_le_mul (mul_le_mul_of_nonneg_left (mag_bdd (ht s)) zero_le_two)
    (he s) (sqrt_nonneg _) (mul_nonneg zero_le_two (sqrt_nonneg _)))

end Tangential.CapTrack
