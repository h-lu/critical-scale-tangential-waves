module
public import Proofs.CylNear.Sequence

/-! Linear motion of the angle in the translated limit, without differentiating the action radius. -/
@[expose] public noncomputable section
namespace Tangential.CylNear
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild CylForm CylStrip CylPath CylColumns CylSize CylReturn CylLow CylFlat

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {M V f u : Field} {B C D T L R l e ε : ℝ} {S : System c T M V} {v : Pt}

open Wall.Blowup
variable {q : ℕ → Section d B R} {α : ℝ} {z : ℕ → ℝ} {p : ℕ → Pt}


namespace Section
variable (w : Section d B R)

def offset (x : Pt) : Pt := (x.1,x.2+w.t)
def localize (f : Field) := f ∘ w.offset
def arg (t : ℝ) := phase d w.h w.ρ w.I w.δ (t+w.t) - w.turns • tau

lemma slope_at (t : ℝ) :
    ∃ r ∈ Ioo (0:ℝ) 1, w.arg t =
      d.K w.h (w.ρ,w.arc + w.h*t*r,w.I)*t + w.angle := by
  let F := fun r => phase d w.h w.ρ w.I w.δ (t*r+w.t)
  let G := fun r => CylPath.rate d w.h w.ρ w.I (w.h*(t*r+w.t))*t
  have hd (r : ℝ) : HasDerivAt F (G r) r := by
    have he := (w.z.derivative w.δ _).comp r (((hasDerivAt_id' _).const_mul t).add_const w.t)
    rw [mul_one] at he
    exact he
  obtain ⟨r,hr,he⟩ := exists_hasDerivAt_eq_slope F G zero_lt_one
    (fun r _ => (hd r).continuousAt.continuousWithinAt) (fun r _ => hd r)
  simp only [F,G,CylPath.rate,mul_zero,mul_one,zero_add,sub_zero,div_one] at he
  refine ⟨r,hr,?_⟩
  rw [arg,angle,arc,tilt,show w.h*w.t + w.h*t*r = w.h*(t*r+w.t) by ring,he]
  ring

end Section

namespace Limit
variable (H : Limit q s ρ y I α)
include H

lemma small_h : Tendsto (fun j => (q j).h) atTop (𝓝 0) := H.small.mono_right nhdsWithin_le_nhds

lemma slow (hz : Tendsto z atTop (𝓝 t)) :
    Tendsto (fun j => (q j).h*(z j+(q j).t)) atTop (𝓝 y) := by
  have he := (H.small_h.mul hz).add H.base
  simpa only [Section.arc,zero_mul,zero_add,← mul_add] using he

lemma freq (hz : Tendsto z atTop (𝓝 y)) :
    Tendsto (fun j => d.K (q j).h ((q j).ρ,z j,(q j).I)) atTop
      (𝓝 (g.Kpath c (ρ,y,I))) := by
  have hc := (PhasePath.speed_regular d.act d.geo d.range.2
    (show (ρ,y,I) ∈ kRange I₀ from ⟨H.slope,H.act⟩)).continuousAt
  have hb := hc.tendsto.comp (H.rho.prodMk_nhds (hz.prodMk_nhds H.action))
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [H.small.eventually (d.close 0 (half_pos he)),Metric.tendsto_nhds.mp hb _
    (half_pos he)] with j hj hk
  specialize hj ((q j).ρ,z j,(q j).I) ⟨(q j).z.slope,(q j).z.act⟩
  rw [norm_iteratedFDeriv_zero,← dist_eq_norm] at hj
  exact (dist_triangle ..).trans_lt ((add_lt_add_of_le_of_lt hj hk).trans_eq (add_halves ε))

lemma phase (hz : Tendsto z atTop (𝓝 t)) :
    Tendsto (fun j => (q j).arg (z j)) atTop (𝓝 (g.Kpath c (ρ,y,I)*t + α)) := by
  choose r hr he using fun j => (q j).slope_at (z j)
  have hi : Tendsto (fun j => (q j).h*z j*r j) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a:=fun j => |(q j).h*z j|) (fun j => ?_) ?_
    · rw [Real.norm_eq_abs,abs_mul,abs_of_pos (hr j).1]
      exact mul_le_of_le_one_right (abs_nonneg _) (hr j).2.le
    simpa using (H.small_h.mul hz).abs
  have hh := H.base.add hi
  rw [add_zero] at hh
  exact (((H.freq hh).mul hz).add H.angle).congr fun j => (he j).symm

end Limit

end Tangential.CylNear
