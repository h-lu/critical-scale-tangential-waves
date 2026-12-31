module
public import Proofs.CylVary.Fixed

/-! Joint continuity of the physical background and control away from the curved part of the tube. -/
@[expose] public noncomputable section
namespace Tangential.CylVary
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild CylPath CylNear CylTrack

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {C B L D e m : ℝ} {η : ℝ → ℝ} {u v M V : Field} {S : Set Pt} {X : ℝ → Pt}

namespace Run
variable (H : Run d η I n a C)
include H


lemma front_cont :
    ContinuousOn (fun p : ℝ × Pt => front d (η p.1) p.1 p.2.2 p.2.1) parameters := by
  have h₁ : Continuous (fun x : Pt => g.B₀ c.upper x.1 x.2) := by
    obtain ⟨f,hf,hs,_⟩ := d.upper.2.2
    rw [← hf]
    exact (hs 0).1.continuous
  intro p hp
  have hm : 0 < PhasePath.slope g (p.1,p.2.2) := d.geo.slope_pos hp.1 _
  let L := fun p : ℝ × Pt => (p.1,p.2.2)
  have hl : Continuous L := continuous_fst.prodMk continuous_snd.snd
  have ha := (PhasePath.amp_smooth d.geo hm).continuousAt.comp (f:=L) (hl.continuousAt (x:=p))
  have hs := (PhasePath.scale_smooth d.geo hm).continuousAt.comp (f:=L) (hl.continuousAt (x:=p))
  have hb := d.act.lines.isUpper.smooth.continuous.continuousAt.comp
    (hs.mul continuous_snd.fst.continuousAt)
  have hz := correction_cont (r:=fun p : ℝ × Pt => p.2.2) (z:=fun p => p.2.1) d hp
    (H.first _ hp) continuous_snd.snd.continuousWithinAt continuous_snd.fst.continuousWithinAt
    (fun p hp => H.upper _ hp.1) (H.circuit _ hp.1).valid
  have hu := d.outer.1.continuous.continuousAt.comp_continuousWithinAt
    (((H.first _ hp).sqrt).mul continuous_snd.fst.continuousWithinAt)
  have hf := ((ha.mul hb).continuousWithinAt (s:=parameters)).add
    (continuous_fst.continuousWithinAt.mul
      (hz.sub (hu.mul ((h₁.comp (continuous_snd.snd.prodMk continuous_snd.fst)).continuousWithinAt))))
  refine hf.congr_of_mem ?_ hp
  intro z _
  change _ = twoThirds (g.slopePath z.1 z.2.2) * c.upper (third (g.slopePath z.1 z.2.2)*z.2.1) +
    z.1 * (d.ξ (√(η z.1)*z.2.1) * g.Bh A (η z.1) (g.tube z.2.2 (η z.1*z.2.1)) -
      d.ξ (√(η z.1)*z.2.1) * g.B₀ c.upper z.2.2 z.2.1)
  rw [← mul_sub,← mul_assoc]
  rfl

lemma potential_cont (δ : ℝ) :
    ContinuousOn (Function.uncurry (potential d η I δ)) parameters :=
  (continuousOn_const.mul (H.front_cont.sub (H.wave_cont δ))).congr
    fun _ hp => potential_eq d (H.pos hp.1) I δ _

lemma exterior (δ : ℝ) :
    ∃ R D : ℝ, 0 < R ∧ 0 < D ∧ ∀ t ∈ segment, ∀ x : Pt, R ≤ |x.1| →
      metric d η t x = 1 ∧ |potential d η I δ t x - 2*g.slopePath t x.2*(|x.1|)| ≤ D := by
  obtain ⟨m,hm,hle⟩ := isCompact_Icc.exists_isMinOn
    (show segment.Nonempty from ⟨0,le_rfl,zero_le_one⟩) H.cont
  have hp := Real.sqrt_pos.mpr (H.pos hm)
  obtain ⟨y,hy⟩ := d.geo.k_max
  obtain ⟨B,hB,hb⟩ := line_bound d.act.lines (d.geo.pos y)
  have hc : 0 ≤ C := (abs_nonneg _).trans (H.wave m hm δ 0)
  refine ⟨2/√(η m),2*(B+C),by positivity,by positivity,fun t ht x hx => ?_⟩
  have he : d.ξ (√(η t)*x.1) = 0 := by
    apply PhaseSeries.vanishes d.outer
    rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact ((div_le_iff₀' hp).mp hx).trans (mul_le_mul_of_nonneg_right
      (Real.sqrt_le_sqrt (hle ht)) (abs_nonneg _))
  rw [metric_eq d (H.pos ht),potential_eq d (H.pos ht),he,mul_zero,add_zero]
  refine ⟨rfl,?_⟩
  have hw := H.wave t ht δ (slow (η t) x)
  rw [coordinate_eq d (H.pos ht)]
  simp only [front,Approximation.extendedB,Built.approx,he,mul_zero,zero_mul,add_zero]
  have h := hb _ ⟨d.geo.slope_pos ht x.2,slope_max d.geo hy ht x.2⟩ x.1
  rw [abs_le] at h
  rw [abs_le] at hw ⊢
  simp only [CylPath.wave,Function.comp_apply,Built.approx] at hw
  constructor <;> linarith only [h.1,h.2,hw.1,hw.2]

end Run

end Tangential.CylVary
