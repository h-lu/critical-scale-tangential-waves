module
public import Proofs.ForcedLimit.Reading

/-! The two signed cost inequalities, with the actual limiting profile at the selected peak. -/
@[expose] public noncomputable section
namespace Tangential.ForcedLimit
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open ForcedPeak ModeChart ModeScale ModeIntegral ModeWindow ModeCompact TubeMeasure
open Wall.Blowup Reflection Deformation ModeAxis ModeWeight

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {B L K h ε m y t s ρ a : ℝ}
  {P : Wall.Layer.Patch g} {b : ModePeak.Bounds L} {σ ξ : Line}
  {H M Y Z D : Steps} {T : ℕ → Line} {Q X : ℕ → Pt} {N : ℕ → ℕ}
  {U F G V R₀ : Solutions} {f u W R v r φ : Field} {p : Pt}


open ModeLocate ModePeak

namespace Scene
variable (e : Scene g c A B H U V F R₀ ξ M b σ T Q K P y s W f)
include e

lemma transfer (n : ℕ) (hp : p.1 ∈ core g (H n)) :
    |ModeWindow.normalized P H F Q n p| ≤
      exp (change H M Q T p.2 n + b.a*(b.B-|p.1|)) := by
  have hz : ModeChart.pair (H n) (base Q n) p ∈ cover g (H n) := core_mem e.geo hp _
  change |windowed P (H n) (base Q n) (inverse g H F Q n) (F n) p| ≤ _
  rw [window_value P hz]
  have h := (e.peaks n).peak
  apply divide h.positive
  apply (h.transfer (z:=ModeChart.pair (H n) (base Q n) p) hp).trans
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (sub_le_sub (e.peaks n).bound le_rfl) b.apos.le))) h.positive.le

lemma bound (p : Pt) (hd : Tendsto D atTop (𝓝 t))
    (hh : ∃ᶠ n in atTop, change H M Q T ((g.b c y)⁻¹*p.2) n ≤ D n) :
    |f p| ≤ exp (t + (b.a*b.B - b.a*(g.b c y)⁻¹*|p.1|)) := by
  let x := contract (g.b c y) p
  have ht : Tendsto (fun n => |H n*x.1|) atTop (𝓝 0) := by
    simpa using (e.focus.zero.mul_const x.1).abs
  have he := ht.eventually (ge_mem_nhds (half_pos P.geo.tubular.1))
  have eq : b.a*b.B - b.a*(g.b c y)⁻¹*|p.1| = b.a*(b.B-|x.1|) := by
    simp only [x,contract,abs_mul,abs_of_pos (inv_pos.mpr e.unit)]
    ring
  rw [eq]
  exact le_of_tendsto_of_tendsto_of_frequently (e.first.value.point p).abs
    ((hd.add_const _).rexp) ((hh.and_eventually he).mono fun n hn =>
      (e.transfer n (p:=x) hn.2).trans (exp_le_exp.mpr (add_le_add hn.1 le_rfl)))

lemma scaled (t : ℝ) : Tendsto (increment H Q T ((g.b c y)⁻¹*t)) atTop
    (𝓝 (σ (c.stress W 0)*t)) := by
  have h := e.weights.increment e.focus e.cell e.matched ((g.b c y)⁻¹*t)
  rw [show g.b c y*σ (c.stress W 0)*((g.b c y)⁻¹*t) = σ (c.stress W 0)*t by
    field_simp [e.unit.ne']] at h
  exact h

lemma rate_pos : 0 < σ (c.stress W 0) :=
  e.weights.rate.pos _ (ModeWeight.range e.planar e.matched)

lemma absolute (p : Pt) :
    |f p| ≤ exp (σ (c.stress W 0)*|p.2| + (b.a*b.B - b.a*(g.b c y)⁻¹*|p.1|)) := by
  have h := (e.scaled p.2).abs
  rw [abs_mul,abs_of_pos e.rate_pos] at h
  refine e.bound p h (Eventually.frequently (Eventually.of_forall fun n => ?_))
  unfold change cost ModeLocate.increment
  rw [abs_div,abs_of_pos (e.step n).pos]
  exact div_le_div_of_nonneg_right ((abs_sub_abs_le_abs_sub ..).trans_eq
    (by rw [sub_sub_sub_cancel_right])) (e.step n).pos.le

lemma right (hn : ∀ z, ∃ᶠ n in atTop, displacement H M Q n < z) (p : Pt) :
    |f p| ≤ exp (σ (c.stress W 0)*p.2 + (b.a*b.B - b.a*(g.b c y)⁻¹*|p.1|)) := by
  let t := (g.b c y)⁻¹*p.2
  refine e.bound p (e.scaled p.2) ((hn (min t 0)).mono fun n hh => ?_)
  have hm := (div_lt_iff₀ ((e.step n).pos)).mp hh
  have hx := mul_le_mul_of_nonneg_right (min_le_left t 0) ((e.step n).pos).le
  have hy := mul_le_mul_of_nonneg_right (min_le_right t 0) ((e.step n).pos).le
  have ht := ((e.peaks n).scale).mono
  have h₁ := ht (show M n ≤ base Q n + H n*t by linarith only [hm,hx])
  have h₂ := ht (show M n ≤ base Q n by linarith only [hm,hy])
  change change H M Q T t n ≤ increment H Q T t n
  rw [change,ModeLocate.increment,cost,cost,abs_of_nonneg (sub_nonneg.mpr h₁),
    abs_of_nonneg (sub_nonneg.mpr h₂),sub_sub_sub_cancel_right]

lemma left (hn : ∀ z, ∃ᶠ n in atTop, z < displacement H M Q n) (p : Pt) :
    |f p| ≤ exp (-(σ (c.stress W 0)*p.2) + (b.a*b.B - b.a*(g.b c y)⁻¹*|p.1|)) := by
  let t := (g.b c y)⁻¹*p.2
  refine e.bound p (e.scaled p.2).neg ((hn (max t 0)).mono fun n hh => ?_)
  have hm := (lt_div_iff₀ ((e.step n).pos)).mp hh
  have hx := mul_le_mul_of_nonneg_right (le_max_left t 0) ((e.step n).pos).le
  have hy := mul_le_mul_of_nonneg_right (le_max_right t 0) ((e.step n).pos).le
  have ht := ((e.peaks n).scale).mono
  have h₁ := ht (show base Q n + H n*t ≤ M n by linarith only [hm,hx])
  have h₂ := ht (show base Q n ≤ M n by linarith only [hm,hy])
  change change H M Q T t n ≤ -increment H Q T t n
  rw [change,ModeLocate.increment,cost,cost,abs_of_nonpos (sub_nonpos.mpr h₁),
    abs_of_nonpos (sub_nonpos.mpr h₂)]
  exact le_of_eq (by ring)

end Scene

end Tangential.ForcedLimit
