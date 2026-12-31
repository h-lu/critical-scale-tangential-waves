module
public import Proofs.Continuation.Least

/-! Physical interpretation of the analytic implicit chart. -/
@[expose] public noncomputable section
namespace Tangential.Galerkin.Frame
open Filter Switching.Low
open scoped Topology
variable {c : Cells} {W : Field} {T : ℝ}
  {b : Frame c T} {h : AxisOrbit c W T} {g : ℝ → ℝ × H T}

def orbitAt (b : Frame c T) (q : ℝ × H T) := stretch q.1 (b.B q.2)

namespace AxisRoot
variable (hg : b.AxisRoot h g)
include hg

lemma base : b.orbitAt (g (c.signal W 0)) = W := by
  rw [orbitAt,hg.value,stretch_one,b.B_val]
  rfl

lemma speed : Tendsto (fun u => (g u).1) (𝓝 (c.signal W 0)) (𝓝 1) := by
  simpa only [hg.value] using hg.analytic.continuousAt.fst.tendsto

lemma input : Tendsto (fun u => (g u).2) (𝓝 (c.signal W 0)) (𝓝 (b.input (h.core b.lines))) := by
  simpa only [hg.value] using hg.analytic.continuousAt.snd.tendsto

lemma length : AnalyticAt ℝ (fun u => T/(g u).1) (c.signal W 0) :=
  analyticAt_const.div ((analytic_fst _).comp hg.analytic) (by simp [hg.value])

lemma length_limit : Tendsto (fun u => T/(g u).1) (𝓝 (c.signal W 0)) (𝓝 T) := by
  simpa only [hg.value,div_one] using hg.length.continuousAt.tendsto

lemma point (p : Pt) :
    Tendsto (fun u => b.B (g u).2 p) (𝓝 (c.signal W 0)) (𝓝 (W p)) := by
  have ht := ((b.at_point p).tendsto _).comp hg.input
  rw [b.B_val] at ht
  exact ht

lemma read (z : ℝ) :
    Tendsto (fun u => c.signal (b.B (g u).2) z) (𝓝 (c.signal W 0)) (𝓝 (c.signal W z)) := by
  have ht := (((b.lines.sample z).comp b.B).continuous.tendsto _).comp hg.input
  change Tendsto _ _ (𝓝 (c.signal (b.B (b.input (h.core b.lines))) z)) at ht
  rw [b.B_val] at ht
  exact ht

lemma equations : ∀ᶠ u in 𝓝 (c.signal W 0), 0 < (g u).1 ∧
    PositiveCell c.upper (b.orbitAt (g u)) ∧ EvenZ (b.orbitAt (g u)) ∧
    c.signal (b.orbitAt (g u)) 0 = u := by
  filter_upwards [hg.root,hg.speed.eventually (lt_mem_nhds one_pos),
    (hg.point 0).eventually_ne (h.cell.2.2 0).ne'] with u hu hr hn
  obtain ⟨hs,he,heq⟩ := (b.axisEq_iff u (g u).1 (g u).2).mp hu
  refine ⟨hr,b.physical_positive hr (mul_div_cancel₀ T hr.ne') heq
    (fun e => hn (congrFun e 0)),he.stretch _,?_⟩
  rw [orbitAt,b.lines.sample_stretch,mul_zero]
  exact hs

lemma solutions : ∀ᶠ u in 𝓝 (c.signal W 0), 0 < (g u).1 ∧
    AxisOrbit c (b.orbitAt (g u)) (T/(g u).1) ∧ c.signal (b.orbitAt (g u)) 0 = u := by
  have hp := h.least.stable b.lines.isUpper (F:=fun u => (b.B (g u).2 : Field))
    hg.point hg.speed (Eventually.of_forall fun _ => b.period _) (hg.equations.mono fun _ hi => hi.2.1)
  filter_upwards [hg.equations,hp] with u hu hl
  exact ⟨hu.1,⟨hu.2.1,hl,hu.2.2.1⟩,hu.2.2.2⟩

lemma half_limit :
    Tendsto (fun u => c.signal (b.orbitAt (g u)) (T/(g u).1/2)) (𝓝 (c.signal W 0))
      (𝓝 (c.signal W (T/2))) := by
  refine (hg.read (T/2)).congr' ?_
  filter_upwards [hg.solutions] with u hu
  rw [orbitAt,b.lines.sample_stretch,← mul_div_assoc,mul_div_cancel₀ _ hu.1.ne']
  rfl

end AxisRoot
end Tangential.Galerkin.Frame
