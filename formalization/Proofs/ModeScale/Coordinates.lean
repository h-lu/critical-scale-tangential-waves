module
public import Proofs.ModeWindow.Nonzero

/-! The normalized cell coordinates with a fixed scale measured at the limiting center. -/
@[expose] public noncomputable section
namespace Tangential.ModeScale
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection ModeBounds ModeChart ModeWindow ModeCompact
open Wall.Blowup
open _root_.Tangential.Geometry

variable {g : Geometry} {h a ρ t s y S η : ℝ} {p x : Pt} {f r R V : Field}
  {H Y Z T : Steps} {U W F G : Solutions} {X : ℕ → Pt} {cell : Cells}

def atLine (ρ h y t : ℝ) := y+h*(ρ⁻¹*t)
def contract (ρ : ℝ) (p : Pt) : Pt := (ρ⁻¹*p.1,ρ⁻¹*p.2)
def slot (ρ h y : ℝ) (p : Pt) : Pt := ModeChart.pair h y (contract ρ p)
def pull (ρ h y : ℝ) (r : Field) := dilate (slide h y r) ρ⁻¹

lemma read (ρ h y : ℝ) (r : Field) (p : Pt) : pull ρ h y r p = r (slot ρ h y p) := rfl

lemma smooth_pull (hr : ContDiff ℝ ∞ r) (ρ h y : ℝ) : ContDiff ℝ ∞ (pull ρ h y r) :=
  smooth_dilate (smooth_slide hr _ _) _

lemma first_x (hr : ContDiff ℝ ∞ r) (ρ h y : ℝ) :
    dx (pull ρ h y r) = ρ⁻¹ • pull ρ h y (dy r) :=
  dx_dilate ((smooth_slide hr _ _).differentiable (by simp)) _

lemma first_y (hr : ContDiff ℝ ∞ r) (ρ h y : ℝ) :
    dy (pull ρ h y r) = (h/ρ) • pull ρ h y (dx r) := by
  rw [pull,dy_dilate ((smooth_slide hr _ _).differentiable (by simp)),tangent hr]
  funext p
  simp only [pull,dilate,Pi.smul_apply,smul_eq_mul,div_eq_mul_inv]
  ring

lemma second_x (hr : ContDiff ℝ ∞ r) (ρ h y : ℝ) :
    dx (dx (pull ρ h y r)) = ρ⁻¹ ^ 2 • pull ρ h y (dy (dy r)) := by
  rw [first_x hr,dx_smul,first_x (dy_smooth hr),smul_smul,sq]

lemma second_y (hr : ContDiff ℝ ∞ r) (ρ h y : ℝ) :
    dy (dy (pull ρ h y r)) = (h/ρ)^2 • pull ρ h y (dx (dx r)) := by
  rw [first_y hr,dy_smul,first_y (dx_smooth hr),smul_smul,sq]

lemma atLine_deriv (ρ h y t : ℝ) : HasDerivAt (atLine ρ h y) (h/ρ) t := by
  simpa only [atLine,div_eq_mul_inv,mul_one] using!
    (((hasDerivAt_id' t).const_mul ρ⁻¹).const_mul h).const_add y

lemma contract_limit (ρ : ℝ) (hx : Tendsto X atTop (𝓝 x)) :
    Tendsto (fun n => contract ρ (X n)) atTop (𝓝 (contract ρ x)) :=
  (hx.fst_nhds.const_mul _).prodMk_nhds (hx.snd_nhds.const_mul _)

lemma line_limit (d : TubeLimit.Center g H Y y) (ρ : ℝ) (ht : Tendsto T atTop (𝓝 t)) :
    Tendsto (fun n => atLine ρ (H n) (Y n) (T n)) atTop (𝓝 y) :=
  ModeWindow.location d (ht.const_mul _)

lemma slot_limit (d : TubeLimit.Center g H Y y) (ρ : ℝ) (hx : Tendsto X atTop (𝓝 x)) :
    Tendsto (fun n => slot ρ (H n) (Y n) (X n)) atTop (𝓝 (y,ρ⁻¹*x.1)) :=
  (line_limit d ρ hx.snd_nhds).prodMk_nhds (hx.fst_nhds.const_mul _)

lemma slot_mem (d : TubeLimit.Center g H Y y) (ρ : ℝ) (hx : Tendsto X atTop (𝓝 x)) :
    ∀ᶠ n in atTop, slot ρ (H n) (Y n) (X n) ∈ cover g (H n) := by
  have he : Tendsto (fun n => |H n*(ρ⁻¹*(X n).1)|) atTop (𝓝 0) := by
    simpa using (d.zero.mul (hx.fst_nhds.const_mul ρ⁻¹)).abs
  exact he.eventually (gt_mem_nhds d.geo.tubular.1)

end Tangential.ModeScale
