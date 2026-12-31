module
public import Proofs.SelectAverage.Regular

/-! The limiting action is continuous and has zero derivative wherever the stress is positive. -/
@[expose] public noncomputable section
namespace Tangential.SelectLaw
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild Tangential.Geometry CapField SelectStress SectionSample SelectCell SelectAverage

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {T K ε : ℝ} {u v f W : Field} {i j : ℕ} {C B β R : ℝ}
    {L Y Z₁ : Steps} {U D : Solutions} {φ : ℕ → ℕ} {H S : Line} {X : ℕ → Pt}

structure Rule (d : Built g c A I₀) (H : Line) : Prop where
  cont : Continuous H
  range : ∀ y, H y ∈ Icc 0 c.HStar
  derivative : ∀ y, HasDerivAt H (speedH g c H y) y

lemma rule (w : Chosen d B L U S) : Rule d (SelectCell.level g S) :=
  ⟨SelectCell.Chosen.normalized w,SelectCell.Chosen.range w,Selected.every w⟩

namespace Rule
variable (w : Rule d H)
include w

lemma action_cont : Continuous (g.limitingI c H) :=
  d.geo.fourThirds_cont.mul (d.act.j_cont.comp_continuous w.cont w.range)

lemma action_nonneg (y : ℝ) : 0 ≤ g.limitingI c H y :=
  mul_nonneg (fourThirds_pos (d.geo.pos y)).le (d.act.j_bij.mapsTo (w.range y)).1

omit w in
lemma boundary (hz : H y = 0) : g.limitingI c H y = g.J c y := by
  rw [limitingI,hz,c.j_zero,J,mul_comm]

lemma interior (hp : 0 < H y) : g.limitingI c H y < g.J c y := by
  have he := d.act.j_anti (show (0:ℝ) ∈ Icc 0 c.HStar from ⟨le_rfl,d.act.lines.hStar_pos.le⟩)
    (w.range y) hp
  rw [c.j_zero] at he
  rw [limitingI,J,mul_comm c.jMax]
  exact mul_lt_mul_of_pos_left he (fourThirds_pos (d.geo.pos y))

lemma positive (h : g.limitingI c H y < g.J c y) : 0 < H y :=
  (w.range y).1.lt_of_ne fun he => h.ne (boundary he.symm)

lemma zero_iff (y : ℝ) : g.limitingI c H y = 0 ↔ H y = c.HStar := by
  rw [limitingI,mul_eq_zero,or_iff_right (fourThirds_pos (d.geo.pos y)).ne',← d.act.j_end]
  exact d.act.j_anti.injOn.eq_iff (w.range y) ⟨d.act.lines.hStar_pos.le,le_rfl⟩

lemma action_d (hy : H y ∈ Ioo 0 c.HStar) : HasDerivAt (g.limitingI c H) 0 y := by
  have hv := ((scale_reg d.geo).differentiable (by simp) y).hasDerivAt
  have hj := (d.act.j_local hy).2.comp y (w.derivative y)
  have he : g.limitingI c H = (scale g)^4 * (c.j ∘ H) := by
    ext z
    rw [limitingI,Pi.mul_apply,Pi.pow_apply,Function.comp_apply,
      ← twoThirds_sq (d.geo.pos z),← third_sq (d.geo.pos z),← pow_mul]
    rfl
  rw [he]
  convert (hv.pow 4).mul hj using 1
  simp only [Pi.pow_apply,Function.comp_apply,speedH,SelectCell.drift,d.act.k_of_stress hy]
  have hp := scale_pos d.geo y
  have ht := d.act.lines.LStar_pos.trans (d.act.bij.1 hy)
  norm_num
  field_simp [tau_pos.ne']
  ring

lemma derivative_zero (h : 0 < H y) : HasDerivAt (g.limitingI c H) 0 y := by
  rcases (w.range y).2.eq_or_lt with he|he
  · refine at_zero (l:=fun _ => 0) w.action_cont continuousAt_const ((w.zero_iff y).mpr he) rfl ?_
    filter_upwards [w.cont.continuousAt.eventually (lt_mem_nhds h)] with z hz hn
    exact w.action_d ⟨hz,(w.range z).2.lt_of_ne (mt (w.zero_iff z).mpr hn)⟩
  exact w.action_d ⟨h,he⟩

end Rule

end Tangential.SelectLaw
