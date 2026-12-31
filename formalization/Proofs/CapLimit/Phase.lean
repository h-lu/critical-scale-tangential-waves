module
public import Proofs.CapSample.Sequence

/-! Passage of the realized angular motion to the frozen constant-speed rotation. -/
@[expose] public noncomputable section
namespace Tangential.CapSample
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild PhasePath PhaseOrbit PhaseDisk CapOrbit CapDrift Wall.Blowup

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {p q : PhasePath.Point} {α β K D B C e R L ε I₁ : ℝ} {u v f F G : Field}
    {X Y z : Pt} {i j k m : ℕ} {z₀ : ℝ → Pt} {T J η θ : ℝ} {w : ℕ → View d a D}

namespace View
variable (m : View d a D)
def theta (u : ℝ) := CylPath.phase d m.h 1 m.I m.δ (u+m.t)

lemma slope_at (t : ℝ) :
    ∃ r ∈ Ioo (0:ℝ) 1, m.theta t = d.K m.h (1,m.arc + m.h*t*r,m.I)*t + m.arg := by
  let F := fun r => CylPath.phase d m.h 1 m.I m.δ (t*r+m.t)
  let G := fun r => CylPath.rate d m.h 1 m.I (m.h*(t*r+m.t))*t
  have hd (r : ℝ) : HasDerivAt F (G r) r := by
    have he := (m.path.derivative m.δ _).comp r (((hasDerivAt_id' _).const_mul t).add_const m.t)
    rw [mul_one] at he
    exact he
  obtain ⟨r,hr,he⟩ := exists_hasDerivAt_eq_slope F G zero_lt_one
    (fun r _ => (hd r).continuousAt.continuousWithinAt) (fun r _ => hd r)
  simp only [F,G,CylPath.rate,mul_zero,mul_one,zero_add,sub_zero,div_one] at he
  refine ⟨r,hr,?_⟩
  rw [theta,arg,arc,show m.h*m.t + m.h*t*r = m.h*(t*r+m.t) by ring,he,sub_add_cancel]

def loc (x : Pt) := d.approx.longPoint m.h 1 m.I m.δ (x.1,x.2+m.t)
lemma loc_mem (x : Pt) : m.loc x ∈ wRange I₀ := m.path.point m.δ _
lemma loc_eq (x : Pt) :
    m.loc x = (1,m.h*(x.2+m.t),x.1,polar m.I (m.theta x.2)) := rfl

end View

namespace Limit
variable (H : Limit w s y I α)
include H

lemma along (t : ℝ) : Tendsto (fun j => (w j).h*(t+(w j).t)) atTop (𝓝 y) := by
  simpa only [View.arc,zero_mul,zero_add,← mul_add] using (H.small_h.mul_const t).add H.slow

lemma freq {z : ℕ → ℝ} (hz : Tendsto z atTop (𝓝 y)) :
    Tendsto (fun j => d.K (w j).h (1,z j,(w j).I)) atTop (𝓝 (g.Kpath c (1,y,I))) := by
  have hc := (speed_regular d.act d.geo d.range.2
    (show (1,y,I) ∈ kRange I₀ from ⟨right_mem_Icc.mpr zero_le_one,H.act⟩)).continuousAt
  have hb := hc.tendsto.comp (tendsto_const_nhds.prodMk_nhds (hz.prodMk_nhds H.action))
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [H.small.eventually (d.close 0 (half_pos he)),Metric.tendsto_nhds.mp hb _
    (half_pos he)] with j hj hk
  specialize hj (1,z j,(w j).I) ⟨(w j).path.slope,(w j).path.act⟩
  rw [norm_iteratedFDeriv_zero,← dist_eq_norm] at hj
  exact (dist_triangle ..).trans_lt ((add_lt_add_of_le_of_lt hj hk).trans_eq (add_halves ε))

lemma theta (t : ℝ) :
    Tendsto (fun j => (w j).theta t) atTop (𝓝 (g.Kpath c (1,y,I)*t+α)) := by
  choose r hr he using fun j => (w j).slope_at t
  have hi : Tendsto (fun j => (w j).h*t*r j) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a:=fun j => |(w j).h*t|) (fun j => ?_) ?_
    · rw [Real.norm_eq_abs,abs_mul,abs_of_pos (hr j).1]
      exact mul_le_of_le_one_right (abs_nonneg _) (hr j).2.le
    simpa using (H.small_h.mul_const t).abs
  have hh := H.slow.add hi
  rw [add_zero] at hh
  exact (((H.freq hh).mul_const t).add H.phase).congr fun j => (he j).symm

lemma site_mem (x : Pt) : CylNear.site g c 1 y I α x ∈ wRange I₀ :=
  ⟨right_mem_Icc.mpr zero_le_one,(act_eq H.act.1 _).trans_le H.act.2⟩

lemma loc (x : Pt) :
    Tendsto (fun j => (w j).loc x) atTop (𝓝 (CylNear.site g c 1 y I α x)) := by
  have hpol : Continuous (fun v : Pt => polar v.1 v.2) := by unfold polar; fun_prop
  exact tendsto_const_nhds.prodMk_nhds ((H.along x.2).prodMk_nhds
    (tendsto_const_nhds.prodMk_nhds ((hpol.tendsto _).comp (H.action.prodMk_nhds (H.theta x.2)))))

end Limit

end Tangential.CapSample
