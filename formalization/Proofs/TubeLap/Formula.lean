module
public import Proofs.TubeLap.Slices

/-! The physical operator multiplied by the square of the tube metric factor. -/
@[expose] public noncomputable section
namespace Tangential.TubeLap
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure

variable {g : Geometry} {h y s : ℝ} {F f : Field} {p : Pt}

def op (h : ℝ) (V F : Field) (x : Pt) := -(h^2)*lap F x + V x * F x

def drift (g : Geometry) (h : ℝ) (p : Pt) := dx (factor g h) p / factor g h p

def D (g : Geometry) (h : ℝ) (V f : Field) (p : Pt) :=
  -(h^2)*dx (dx f) p + h^2 * drift g h p * dx f p -
    factor g h p ^ 2 * dy (dy f) p - factor g h p * h * g.curvature p.1 * dy f p +
    factor g h p ^ 2 * V (chart g h p) * f p

def B (g : Geometry) (h : ℝ) (f : Field) (p : Pt) :=
  -(2*h) * dx f p + h * drift g h p * f p

lemma formula (hg : g.Admissible) (hp : p ∈ cover g h) (hf : ContDiff ℝ ∞ F) (V : Field) :
    D g h V (g.tubeField h F) p = factor g h p ^ 2 * op h V F (chart g h p) := by
  have hx := (factor_pos hg hp).ne'
  rw [D,drift,first_x hg hf,first_y hg hf,second_x hg hf,second_y hg hf,op,frame_trace hg hf p.1]
  rw [show g.tubeField h F p = F (chart g h p) from rfl]
  field_simp
  ring

lemma dx_congr {G : Field} (he : F =ᶠ[𝓝 p] G) : dx F =ᶠ[𝓝 p] dx G := by
  filter_upwards [eventually_eventually_nhds.mpr he] with q hq
  change F =ᶠ[𝓝 q] G at hq
  exact (hq.comp_tendsto (show Tendsto (fun t => (t,q.2)) (𝓝 q.1) (𝓝 q)
    from tendsto_id.prodMk_nhds tendsto_const_nhds)).deriv_eq

lemma dy_congr {G : Field} (he : F =ᶠ[𝓝 p] G) : dy F =ᶠ[𝓝 p] dy G := by
  filter_upwards [eventually_eventually_nhds.mpr he] with q hq
  change F =ᶠ[𝓝 q] G at hq
  exact (hq.comp_tendsto (show Tendsto (fun t => (q.1,t)) (𝓝 q.2) (𝓝 q)
    from tendsto_const_nhds.prodMk_nhds tendsto_id)).deriv_eq

lemma germ {G : Field} (he : F =ᶠ[𝓝 p] G) (g : Geometry) (h : ℝ) (V : Field) :
    D g h V F p = D g h V G p := by
  rw [D,D,(dx_congr he).eq_of_nhds,(dy_congr he).eq_of_nhds,
    (dx_congr (dx_congr he)).eq_of_nhds,(dy_congr (dy_congr he)).eq_of_nhds,he.eq_of_nhds]

lemma read (hg : g.Admissible) (hp : p ∈ cover g h) (hf : ContDiff ℝ ∞ F)
    (he : ∀ q ∈ cover g h, F (chart g h q) = f q) (V : Field) :
    D g h V f p = factor g h p ^ 2 * op h V F (chart g h p) := by
  have ht : g.tubeField h F =ᶠ[𝓝 p] f := by
    filter_upwards [cover_open.mem_nhds hp] with q hq using he _ hq
  exact (germ ht g h V).symm.trans (formula hg hp hf V)

end Tangential.TubeLap
