module
public import Proofs.TrialBound.Index
public import Proofs.Chart.Join

/-! The twenty-four middle trials, the entry seam and the last angular trace. -/
@[expose] public noncomputable section
namespace Tangential.Certificate.TrialBound
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Chart
variable {V : Line}

def curve (s : Bool) (t : ℝ) := graphJet (chart.w s t)

lemma value (s : Bool) (t : ℝ) : Trials.value (curve s t) = chart.w s t := rfl

lemma first_join :
    Trials.sup (Trials.value (U 0 1.62) -
      (Trials.value (curve false 0.194) + (0.44:ℝ) • Trials.value (curve true 0.194))) < 0.005 := by
  rw [value,value,show U 0 1.62 = middle p00 1.62 from rfl,middle,
    show (1.62:ℝ) = p00.right by change (1.62:ℝ) = (↑(1620:ℤ):ℝ)/1000; norm_num,
    p00.legal.coord_right,jet_value]
  refine (sup_le (r:=2/1000) fun p => ?_).trans_lt (by norm_num)
  simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Chart.Data.w,physical_apply]
  split
  · rw [abs_sub_comm,show (0.194:ℝ) = 194/1000 by norm_num,show (0.44:ℝ) = 44/100 by norm_num]
    exact join_eval _
  norm_num

lemma final_trace (s : ℝ) : Trials.value (U 23 0.32) (s,π) = 0 := by
  rw [show U 23 0.32 = middle p23 0.32 from rfl,middle,
    show (0.32:ℝ) = p23.left by change (0.32:ℝ) = (↑(320:ℤ):ℝ)/1000; norm_num,
    p23.legal.coord_left,jet_value,physical_apply]
  split
  · exact p23.legal.terminal (.inl rfl) p23.end_ok _ (by simp)
  rfl

theorem middle_trials (hv : IsUpper V) : Trials.Middle V (curve false) (curve true) U := by
  refine ⟨fun i => ?_,fun i j hij => ?_,first_join,final_trace⟩
  · obtain ⟨δ,j,a,h⟩ := listed i
    refine ⟨panel_poly h.legal,fun k hk => ?_⟩
    rw [← h.left,← h.right] at hk
    have ht := h.legal.coord_bound hk
    have he := residual hv h.legal h.tight ht
    have hs := TrialWeak.trial_level hv h.legal h.test ht (jet_value ..)
    rw [h.legal.k_coord] at he hs
    dsimp only
    rw [← h.gap]
    exact ⟨trial hv (h.legal.modes _),sup_small h.legal h.small ht,mass_large h.legal h.large ht,
      he.1,he.2,hs⟩
  obtain ⟨_,_,_,h⟩ := listed i
  obtain ⟨_,_,_,g⟩ := listed j
  rw [U,U,middle,middle,← h.left,← g.right,h.legal.coord_left,g.legal.coord_right]
  exact sup_near h.legal g.legal (adjacent i j hij)

end Tangential.Certificate.TrialBound
