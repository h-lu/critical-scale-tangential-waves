module
public import Proofs.SelectCell.Upper

/-! Frozen stress and the exact cancellation of potential derivatives in the corrected slow source. -/
@[expose] public noncomputable section
namespace Tangential.SelectCell
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild Tangential.Geometry CapField SelectStress SectionSample

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {u v f W : Field} {i j : ℕ} {C B β R : ℝ}
    {L Y Z₁ : Steps} {U D : Solutions} {φ : ℕ → ℕ} {H S : Line} {X : ℕ → Pt}

namespace Zoom
variable (w : Zoom d B L U Y y W)
include w

lemma density_limit (t s : ℝ) :
    Tendsto (sample A L U Y (fun h f =>
      SelectStress.density (metric d h) (background d h) (value d h f)) t s) atTop
    (𝓝 (scale g y ^ 6 * stressDensity c.upper W (cellPoint g y t s))) := by
  have hh := w.height t s
  have hb := (w.trace t s).1
  have hu := (w.speed t s).2
  have hp := w.momentum_limit t s
  have he := ((((hu.pow 2).div_const 2).add (hb.mul (hh.pow 2))).sub
    ((hh.pow 3).div_const 3)).sub ((hp.pow 2).div_const 2)
  refine he.mono_right ?_
  rw [lead_eq d.geo,stressDensity,cellPoint]
  apply le_of_eq
  congr 1
  ring

lemma sheet_point (t s : ℝ) :
    Tendsto (sample A L U Y (sheet d 0) t s) atTop
    (𝓝 (scale g y ^ 6 * stressDensity c.upper W (cellPoint g y t s))) := by
  have hq := (w.flat t s).1.mul (w.density_limit t s)
  rw [one_mul] at hq
  apply hq.congr
  intro n
  simp only [sample,sheet,stressAt,mul_zero,zero_smul,add_zero,Pi.mul_apply]

lemma change_point (t s : ℝ) :
    Tendsto (sample A L U Y (change d (drift g y)) t s) atTop
      (𝓝 (drift g y * (5 * (scale g y ^ 6 * stressDensity c.upper W (cellPoint g y t s)) +
        4 * (scale g y^6 * dy W (cellPoint g y t s)^2)))) := by
  obtain ⟨hm,hx,hy⟩ := w.flat t s
  obtain ⟨hv,ht,hr⟩ := w.trace t s
  obtain ⟨he,he'⟩ := w.vanishing t s
  have hu := w.height t s
  obtain ⟨ha,hb⟩ := w.speed t s
  have hp := w.momentum_limit t s
  have hq := w.density_limit t s
  have hd := (hu.const_mul 2).add (hb.const_mul s)
  have h₁ := ((hx.mul hq).add ((hm.mul ht).mul (hu.pow 2))).add (ha.mul he')
  have h₂ := ((hm.const_mul 5).mul hq).add ((hm.const_mul 4).mul (hp.pow 2))
  have h₃ := (hm.mul ((hv.const_mul 2).add (hr.const_mul s))).mul (hu.pow 2)
  have h₄ := (hy.const_mul s).mul hq
  have h₅ := h₁.add ((((h₂.sub h₃).sub h₄).sub (hd.mul he)).const_mul (drift g y))
  refine h₅.mono_right (le_of_eq ?_)
  rw [lead_d d.geo d.act.lines]
  congr 1
  ring

end Zoom

end Tangential.SelectCell
