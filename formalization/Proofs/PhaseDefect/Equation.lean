module
public import Proofs.PhaseTrace.Physical

/-! Cancellation in the actual first-order system after eliminating momentum. -/
@[expose] public noncomputable section
namespace Tangential.PhaseDefect
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PhasePath PhaseUpper PhaseBuild PhaseBound PhaseWindow PhaseMetric

variable {g : Geometry} {c : Cells} {A : ℝ → Field}
  {I ρ y s t a : ℝ} {q : KPoint} {x : WPoint} {Z : Pt} {n m : ℕ}
  {F G J : ℝ → Profile} {K L : ℝ → Speed} {p : Point} {k : Point → ℝ}

variable (d : Built g c A I)

def physical := equation (d.approx.metric g) (d.approx.extendedB g c A)
  d.K d.W (d.approx.momentum g)

lemma comparison (n : ℕ) :
    Close I (n+1) (physical d)
      (equation (formalA g) (formalB d n) (approxK d n) (approxW d n) (approxV d n)) := by
  have hw := compareW d n
  have ha := PhaseMetric.bound d
  have he := PhaseMetric.error d (n+1)
  have hu := hw.factor (PhaseTrace.upper d) (PhaseTrace.difference d n)
  have hv := ((hu.scale 2).sub (hw.mul hw)).factor ha he
  have hs := (hw.normal.factor ha he).normal
  have ht := (momentum d n).move d.geo (actualK d) (compareK d n)
  exact (hv.sub hs).sub ht

theorem force (n : ℕ) : Rapid (PhaseMetric.strip I) n (physical d) :=
  ((comparison d n).transfer (small_force d n)).lower (Nat.le_succ _)

lemma exact_equation :
    Near (PhaseMetric.strip I) ((d.approx.metric g)⁻¹ * physical d) (d.approx.R g c A) := by
  filter_upwards [(PhaseMetric.bound d).reg,lower d] with t ht hl x hx
  have hp := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (hl _ hx)
  filter_upwards [(ht _ hx).continuousAt.eventually (lt_mem_nhds hp)] with z hz
  let a := d.approx.metric g t
  let u := d.approx.W t
  let v := d.approx.momentum g t
  let k := d.approx.K t
  let B := d.approx.extendedB g c A t
  change (a z)⁻¹ * (a z * (2 * (B z * u z) - u z * u z) -
    sDer (fun x => a x * sDer u x) z - drift t k v z) =
    -sDer (fun x => a x * sDer u x) z / a z - drift t k v z / a z +
      2 * B z * u z - u z ^ 2
  have hn : a z ≠ 0 := hz.ne'
  field_simp
  ring

theorem rapid (n : ℕ) : Rapid (PhaseMetric.strip I) n (d.approx.R g c A) := by
  have hh := (inverse d).times (force d n)
  rw [zero_add] at hh
  exact hh.congr (exact_equation d)

theorem residual (m : ℕ) (a : ℝ) :
    Flat fun e h => ∀ x ∈ wRange I,
      exp (a*|x.2.2.1|) * ‖iteratedFDeriv ℝ m (d.approx.R g c A h) x‖ ≤ e :=
  PhaseBound.flat (rapid d) m a

end Tangential.PhaseDefect
