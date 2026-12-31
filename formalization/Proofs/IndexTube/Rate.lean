module
public import Proofs.IndexTube.Zoom

/-! Exact frequency factors at both endpoints and for positive intermediate stress. -/
@[expose] public noncomputable section
namespace Tangential.IndexTube
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild IndexBlock IndexLimit IndexSum WaveTube Tangential.Geometry SectionSample

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {i j m : ℕ} {C B T M R l ε e z D α β k w v : ℝ}
    {u f W : Field} {L Y Z₁ : Steps} {U : Solutions} {φ ψ : ℕ → ℕ} {X : ℕ → Pt} {H : Line}

def rate (c : Cells) (a : ℝ) := c.k (c.j a) / π

def densityK (g : Geometry) (c : Cells) (H : Line) (y : ℝ) :=
  g.limitingK c H y / π

lemma rate_zero (d : Built g c A I₀) : rate c 0 = 0 := by
  rw [rate,Cells.j_zero,d.act.end_value,zero_div]

lemma rate_flat (d : Built g c A I₀) : rate c c.HStar = 2/c.LStar := by
  rw [rate,d.act.j_end,d.act.localLaw.value,Cells.LStar,tau]
  field_simp [d.act.lines.kStar_pos.ne']

lemma rate_wave (d : Built g c A I₀) (ha : a ∈ Ioo 0 c.HStar) :
    rate c a = 2/c.L a := by
  rw [rate,d.act.k_of_stress ha,tau]
  field_simp [(d.act.lines.LStar_pos.trans (d.act.bij.mapsTo ha)).ne']

lemma rate_pos (d : Built g c A I₀) (ha : a ∈ Ioc 0 c.HStar) : 0 < rate c a := by
  rcases ha.2.eq_or_lt with he|he
  · rw [he,rate_flat d]
    exact div_pos two_pos d.act.lines.LStar_pos
  have hh : a ∈ Ioo 0 c.HStar := ⟨ha.1,he⟩
  rw [rate_wave d hh]
  exact div_pos two_pos (d.act.lines.LStar_pos.trans (d.act.bij.mapsTo hh))

lemma density_eq (g : Geometry) (c : Cells) (H : Line) (y : ℝ) :
    densityK g c H y = rate c (H y) / (scale g y)⁻¹ := by
  rw [densityK,limitingK,rate,scale,div_inv_eq_mul]
  ring

lemma density_cont (d : Built g c A I₀) (hs : g.StressLimits c A L U H) :
    Continuous (densityK g c H) := by
  have h₁ := d.act.j_cont.comp_continuous hs.1.continuous hs.2.2.1
  have h₂ := d.act.k_cont.comp_continuous h₁ (fun y => d.act.j_bij.mapsTo (hs.2.2.1 y))
  exact (d.geo.third_cont.mul h₂).div_const _

lemma density_integral (g : Geometry) (c : Cells) (H : Line) :
    (∫ y in 0..g.ell, densityK g c H y) = g.indexDensity c H := by
  simp only [densityK,indexDensity,intervalIntegral.integral_div]

lemma attain {F : ℕ → Data} (d : Built g c A I₀) (ha : a ∈ Icc 0 c.HStar)
    (hf : Near F (c.U W)) (h₁ : a ∈ Ioo 0 c.HStar → Translate W (c.WH a))
    (h₂ : a = c.HStar → W = liftLine c.w₀) (h₃ : a = 0 → W = 0 ∨ Translate W c.Q)
    (hε : 0 < ε) (A₀ : ℝ) : Attains F A₀ (rate c a) ε := by
  rcases ha.1.eq_or_lt with he|he
  · subst a
    rw [rate_zero d]
    exact hf.pulse d.act.planar (h₃ rfl) hε _
  rcases ha.2.eq_or_lt with hh|hh
  · subst a
    rw [rate_flat d]
    rw [h₂ rfl,Cells.U_w₀] at hf
    exact hf.flat d.act.lines hε _
  have hi := show a ∈ Ioo 0 c.HStar from ⟨he,hh⟩
  rw [rate_wave d hi]
  exact hf.translated d.act.planar (d.act.planar.wave (d.act.bij.mapsTo hi)) (h₁ hi) hε _

end Tangential.IndexTube
