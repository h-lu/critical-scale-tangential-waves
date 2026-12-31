module
public import Proofs.SelectAverage.Window

/-! At positive stress, one whole frozen period gives a translation-independent limiting derivative. -/
@[expose] public noncomputable section
namespace Tangential.SelectAverage
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild Tangential.Geometry CapField SelectStress SectionSample SelectCell

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {T K ε : ℝ} {u v f W : Field} {i j : ℕ} {C B β R : ℝ}
    {L Y Z₁ : Steps} {U D : Solutions} {φ : ℕ → ℕ} {H S : Line} {X : ℕ → Pt}

def window (g : Geometry) (c : Cells) (S : Line) (y : ℝ) :=
  duration c (SelectCell.level g S y) / scale g y

def ode (g : Geometry) (c : Cells) (S : Line) (y : ℝ) :=
  let j := c.j (SelectCell.level g S y)
  SelectCell.drift g y * (5 * S y + 4 * (scale g y^5 * (c.k j * j)))

lemma rate_integral (d : Built g c A I₀) (hm : Matched (c.U W)) (he : c.stress W 0 = SelectCell.level g S y)
    (ha : SelectCell.level g S y ∈ Ioc 0 c.HStar) :
    (∫ t in (0:ℝ)..window g c S y,
      SelectCell.drift g y * (5 * (scale g y^5 * c.stress W 0) +
        4 * (scale g y^5 * kinetic W (scale g y*t)))) / window g c S y =
      ode g c S y := by
  have hr := scale_pos d.geo y
  have ht : 0 < window g c S y := div_pos (duration_pos d ha) hr
  have hi : Continuous (fun t => 4 * (scale g y^5 * kinetic W (scale g y*t))) :=
    continuous_const.mul (continuous_const.mul
      ((kinetic_cont d.act.lines hm).comp (continuous_const.mul continuous_id)))
  have h₁ : scale g y^5 * c.stress W 0 = S y := by
    rw [he,SelectCell.level,mul_div_cancel₀ _ (pow_ne_zero _ hr.ne')]
  have h₂ := fast_average d hm he ha hr
  change (∫ t in (0:ℝ)..window g c S y, _) = window g c S y * _ at h₂
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add intervalIntegrable_const (hi.intervalIntegrable _ _),
    intervalIntegral.integral_const,sub_zero,smul_eq_mul,h₁,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,h₂,ode]
  field_simp

namespace Selected
variable (w : Chosen d B L U S)
include w

lemma averaged (β : ℝ) (ht : 0 < T) (z : ℝ) :
    Tendsto (fun n => mean T (L n) (stressSeq d β L U n) z) atTop (𝓝 (S z)) := by
  obtain ⟨C,_,hc⟩ := regular d w.loc w.pos w.seq β
  have hh := mean_limit (Y:=fun _ => z) (L:=L) (l:=fun _ => S z)
    (hc.mono fun _ he => he.1) (fun t =>
      w.moving β (by simpa using (w.to_zero.mul_const t).const_add z)) T
  rwa [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_div_cancel_left₀ _ ht.ne'] at hh

lemma block (hy : Tendsto Y atTop (𝓝 y)) (hw : LocalSmooth (TubeLimit.seen g A L Y U) W)
    (ha : SelectCell.level g S y ∈ Ioc 0 c.HStar) :
    Tendsto (fun n => mean (window g c S y) (L n) (slopeSeq d (SelectCell.drift g y) L U n) (Y n))
      atTop (𝓝 (ode g c S y)) := by
  obtain ⟨_,K,hk⟩ := regular d w.loc w.pos w.seq (SelectCell.drift g y)
  have q : Zoom d B L U Y y W := ⟨w.loc,w.pos,w.seq,hy,hw⟩
  have ht := mean_limit (L:=L) (Y:=Y) (hk.mono fun _ he => he.2.1)
    q.rate_limit (window g c S y)
  rwa [rate_integral d q.matched (SelectCell.Chosen.identify w hy hw) ha] at ht

lemma uniform (ha : SelectCell.level g S y ∈ Ioc 0 c.HStar) :
    Tendsto (fun p : ℕ × ℝ =>
      mean (window g c S y) (L p.1) (slopeSeq d (SelectCell.drift g y) L U p.1) p.2)
      (atTop ×ˢ 𝓝 y) (𝓝 (ode g c S y)) := by
  apply tendsto_of_subseq_tendsto
  intro p hp
  have h₁ : Tendsto (fun n => (p n).1) atTop atTop := tendsto_fst.comp hp
  have h₂ : Tendsto (fun n => (p n).2) atTop (𝓝 y) := tendsto_snd.comp hp
  obtain ⟨σ,hσ,hj⟩ := strictMono_subseq_of_tendsto_atTop h₁
  have s := w.subseq hj
  have hz := h₂.comp hσ.tendsto_atTop
  obtain ⟨ψ,hψ,W,hW,_⟩ := TubeLimit.extract d.geo d.upper w.pos s.seq hz
  exact ⟨σ ∘ ψ,block (s.subseq hψ) (hz.comp hψ.tendsto_atTop) (W:=W) hW ha⟩

lemma slow (ha : SelectCell.level g S y ∈ Ioc 0 c.HStar) : HasDerivAt S (ode g c S y) y := by
  have ht : 0 < window g c S y := div_pos (duration_pos d ha) (scale_pos d.geo y)
  obtain ⟨_,_,hk⟩ := regular d w.loc w.pos w.seq (SelectCell.drift g y)
  refine derivative (G:=fun n => mean (window g c S y) (L n)
    (slopeSeq d (SelectCell.drift g y) L U n)) ?_ (averaged w (SelectCell.drift g y) ht) (uniform w ha)
  filter_upwards [hk] with n hn z using
    mean_deriv hn.2.2 hn.2.1.1 hn.2.1.2 _ _ _

end Selected

end Tangential.SelectAverage
