module
public import Proofs.CapLimit.Compact

/-! Uniform growth control and pointwise convergence of both components of the translated trace. -/
@[expose] public noncomputable section
namespace Tangential.CapSample
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild PhasePath PhaseOrbit PhaseDisk CapOrbit CapDrift Wall.Blowup

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {p q : PhasePath.Point} {α β K D B C e R L ε I₁ : ℝ} {u v f F G : Field}
    {X Y z : Pt} {i j k m : ℕ} {z₀ : ℝ → Pt} {T J η θ : ℝ} {w : ℕ → View d a D}

open CapField

def cauchy (f : Field) : Pair := (fun s => f (s,0),fun s => dy f (s,0))

namespace View
variable (w : View d a D)

def data := trace d w.h w.t w.v
def center := base w.h w.t (zed d w.h w.I w.δ w.t)

lemma center_eq : w.center = (1,w.arc,polar w.I w.arg) := rfl
lemma center_mem : w.center ∈ zone I₀ := CapEmbed.disk w.path.act _ _

lemma first_bd (s : ℝ) : |w.data.1 s| ≤ 2 := w.sup (s,0) (by simpa using zero_le_one.trans w.width)

lemma dy_bd (hD : 0 < D) (s : ℝ) :
    |dy w.v (s,0)| ≤ 2*2+(2*(D*(2+|s|))+1)+1 := by
  have ht (x : Pt) (hx : x ∈ square (s,0) 1) : |x.2| ≤ w.size :=
    le_trans (by simpa using hx.2) w.width
  refine local_dy_bound (c2 w.reg) (by norm_num) (by positivity) (fun x hx => w.sup x (ht x hx))
    (fun x hx => (w.lap_bound x (ht x hx)).trans ?_)
  have hx' : |x.1|-|s| ≤ 1 := (abs_sub_abs_le_abs_sub _ _).trans hx.1
  gcongr 2*(D*?_)+1
  linarith only [hx']

lemma second_bd (hD : 0 < D) (s : ℝ) : |w.data.2 s| ≤ (12+8*D)*exp |s| := by
  change |dy w.v (s,0)/metric d w.h (w.t,s)| ≤ _
  rw [abs_div,abs_of_pos (metric_pos w.path.valid _),div_le_iff₀ (metric_pos w.path.valid _)]
  refine (w.dy_bd hD s).trans (le_trans ?_ (mul_le_mul_of_nonneg_left
    (metric_min w.path.valid (w.t,s)) (by positivity)))
  have he : |s| + 1 ≤ exp |s| := add_one_le_exp _
  nlinarith only [he,abs_nonneg s,mul_le_mul_of_nonneg_left he hD.le,mul_nonneg hD.le (abs_nonneg s)]

lemma data_cont : Continuous w.data.1 ∧ Continuous w.data.2 :=
  ⟨w.reg.continuous.comp (show Continuous (fun s : ℝ => (s,(0:ℝ))) by fun_prop),
    ((diff_dy (c2 w.reg)).continuous.comp (by fun_prop : Continuous (fun s : ℝ => (s,(0:ℝ))))).div
      ((metric_smooth w.path.valid).continuous.comp (by fun_prop : Continuous (fun s : ℝ => (w.t,s))))
      (fun _ => (metric_pos w.path.valid _).ne')⟩

end View

namespace Limit
variable (H : Limit w s y I α)
include H

lemma metric (r : ℝ) :
    Tendsto (fun j => CapField.metric d (w j).h ((w j).t,r)) atTop (𝓝 1) := by
  refine Metric.tendsto_nhds.mpr fun e he => ?_
  filter_upwards [H.small.eventually (CylPath.close d (half_pos he))] with j hj
  rw [Real.dist_eq]
  exact (hj _ (w j).path.slope (r,(w j).t)).1.trans_lt (half_lt_self he)

lemma second (hv : ModeCompact.First (fun j => (w j).v) f) (r : ℝ) :
    Tendsto (fun j => (w j).data.2 r) atTop (𝓝 ((cauchy f).2 r)) := by
  simpa only [div_one] using! (hv.tangent.point (r,0)).div (H.metric r) one_ne_zero

lemma center : Tendsto (fun j => (w j).center) atTop (𝓝 (1,y,polar I α)) := by
  have hpol : Continuous (fun v : Pt => polar v.1 v.2) := by unfold polar; fun_prop
  exact tendsto_const_nhds.prodMk_nhds
    (H.slow.prodMk_nhds ((hpol.tendsto _).comp (H.action.prodMk_nhds H.phase)))

end Limit

end Tangential.CapSample
