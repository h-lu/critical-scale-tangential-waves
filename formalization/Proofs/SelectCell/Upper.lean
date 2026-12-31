module
public import Proofs.SelectCell.Metric

/-! The leading upper potential varies by a normal dilation and the homogeneity factor two. -/
@[expose] public noncomputable section
namespace Tangential.SelectCell
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild Tangential.Geometry CapField SelectStress SectionSample

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {u v f W : Field} {i j : ℕ} {C B β R : ℝ}
    {L Y Z₁ : Steps} {U D : Solutions} {φ : ℕ → ℕ} {H S : Line} {X : ℕ → Pt}

open Wall.Expansion

def lead (g : Geometry) (c : Cells) : Field := fun p => g.B₀ c.upper p.1 p.2
def drift (g : Geometry) : Line := fun y => deriv (scale g) y / scale g y

lemma scale_reg (hg : g.Admissible) : ContDiff ℝ ∞ (scale g) := hg.smooth_pow _

lemma drift_cont (hg : g.Admissible) : Continuous (drift g) :=
  ((scale_reg hg).continuous_deriv (by simp)).div (scale_reg hg).continuous
    fun y => (scale_pos hg y).ne'

lemma lead_eq (hg : g.Admissible) (c : Cells) (y s : ℝ) :
    lead g c (y,s) = scale g y^2 * c.upper (scale g y*s) := by
  simp only [lead,B₀,scale,third_sq (hg.pos y)]

lemma lead_d (hg : g.Admissible) (hc : c.Lines) (y s : ℝ) :
    dx (lead g c) (y,s) = drift g y * (2 * lead g c (y,s) + s*dy (lead g c) (y,s)) := by
  have ha := ((scale_reg hg).differentiable (by simp) y).hasDerivAt
  have hu := (hc.2.2.2.1.differentiable (by simp) (scale g y*s)).hasDerivAt
  have hx := (ha.pow 2).mul (hu.comp y (ha.mul_const s))
  have hy := (hu.comp s ((hasDerivAt_id' s).const_mul (scale g y))).const_mul (scale g y ^ 2)
  simp only [dx,dy,lead_eq hg]
  erw [hx.deriv,hy.deriv]
  simp only [drift,Function.comp_apply,Pi.pow_apply]
  norm_num
  field_simp [(scale_pos hg y).ne']

lemma along {T : ℝ → Field} (ht : All δ T) (hd : 0 < δ) (hf : First T f)
    (hl : Tendsto L atTop (𝓝[>] 0)) (hx : Tendsto X atTop (𝓝 x)) :
    Tendsto (fun n => T (L n) (X n)) atTop (𝓝 (f x)) := by
  have hs := ht.series.local_limit hd hf
  have he : Tendsto (fun n => T (L n) (X n) - f (X n)) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨K,hK,hk⟩ := Metric.tendstoLocallyUniformlyOn_iff.mp hs ε hε x (mem_univ _)
    rw [nhdsWithin_univ] at hK
    filter_upwards [hx.eventually hK,hl.eventually hk] with n hn hh
    rw [dist_zero_right,Real.norm_eq_abs,← Real.dist_eq,dist_comm]
    exact hh _ hn
  simpa only [Function.comp_def,sub_add_cancel,zero_add] using
    he.add (((ht.smooth hd hf).continuous.tendsto x).comp hx)

lemma Zoom.trace (w : Zoom d B L U Y y W) (t s : ℝ) :
    Tendsto (fun n => background d (L n) (atSpot L Y t s n)) atTop (𝓝 (lead g c (y,s))) ∧
    Tendsto (fun n => dx (background d (L n)) (atSpot L Y t s n) / L n) atTop
      (𝓝 (dx (lead g c) (y,s))) ∧
    Tendsto (fun n => dy (background d (L n)) (atSpot L Y t s n)) atTop
      (𝓝 (dy (lead g c) (y,s))) := by
  have ht := d.coeff.trace
  have hf : First d.coeff.T (lead g c) := by
    have hh : First d.coeff.T (term d.coeff.T 0) := ht.series.first ht.radius
    rw [ht.start] at hh
    exact hh
  obtain ⟨_,hx,hy⟩ := ht.series.next ht.radius hf
  have hz := w.arc t s
  refine ⟨?_,?_,?_⟩
  · have h₀ := along ht.series ht.radius hf w.seq.1 hz
    exact h₀
  case refine_3 =>
    have h₁ := along ht.series.y ht.radius hy w.seq.1 hz
    exact h₁
  apply (along ht.series.x ht.radius hx w.seq.1 hz).congr'
  filter_upwards [w.seq.1.eventually d.valid] with n hn
  exact (slow_dx d hn.1 _).symm

end Tangential.SelectCell
