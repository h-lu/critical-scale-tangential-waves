module
public import Proofs.Traces.Chain
public import Proofs.Traces.LongBand

/-! For the exact stress path, all the regular joins and the extension
to frequency zero are now accounted for. -/
@[expose] public noncomputable section
namespace Tangential.Certificate
open Galerkin PeriodLaw Set
variable {c : Cells} {F : ℝ → Field} {P : Line} {m : Frame c tau}

def LastGap (V : Line) := LongGap V (tau/(320/1000)) (6/10)
  (physical (320/1000) (p23.W unit 1))

def Entry (b : Frame c tau) (F : ℝ → Field) (P : Line) :=
  Located b F P (1620/1000) (p00.legal.curve (-1)) (1/10/4)

lemma last_k : p23.k 1 = 320/1000 := by
  have h := p23.legal.k_coord p23.left
  rw [p23.legal.coord_left] at h
  exact h

lemma last_trial (hc : c.Lines) :
    EndTrial c.upper (tau/(320/1000)) (6/10) (physical (320/1000) (p23.W unit 1)) := by
  have he : p23.k 1 * (tau/(320/1000)) = tau := by
    rw [last_k,mul_div_cancel₀ _ (by norm_num)]
  have h := p23.legal.end_trial hc.isUpper p23.end_ok he
  rw [last_k] at h
  exact h

lemma last_eq (hc : c.Lines) :
    (last_trial hc).angles (320/1000) = p23.legal.curve 1 := by
  apply BoundedContinuousFunction.ext
  intro p
  rw [congrFun ((last_trial hc).angles_eq (by norm_num : (0:ℝ) < 320/1000) le_rfl) p,
    tile_same _ (last_trial hc).dom.period,physical,
    stretch_inv (by norm_num : (0:ℝ) < 320/1000),p23.legal.curve_eq]

theorem period (hp : ValleyPath c F P) (hs : Spectrum c.upper)
    (hl : LastGap c.upper) (he : Entry m F P) :
    ∀ H ∈ Ioo 0 c.HStar, deriv (c.lengthH F P) H < 0 := by
  have h := EndTrial.band hp.lines (last_trial hp.lines) (w:=320/1000) rfl hl
  apply Band.finish (m:=m) hp h
  rw [last_eq hp.lines]
  exact (hs.chain hp he).transfer (by rw [dist_self]; norm_num)

end Tangential.Certificate
