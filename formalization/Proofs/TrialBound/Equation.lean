module
public import Proofs.TrialBound.Norm
public import Proofs.TrialBound.Budget
public import Proofs.Chart.Physical

/-! The trial residual on the actual half strip. -/
@[expose] public noncomputable section
namespace Tangential.Certificate.TrialBound
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Spectral
variable {v : Panel} {δ j a t : ℝ} {V : Line} {f X Y : Field}

def jetAt (v : Panel) (t : ℝ) := graphJet (physical 1 (v.W unit t))
def middle (v : Panel) (k : ℝ) := jetAt v (v.coord k)

lemma jet_value (v : Panel) (t : ℝ) : Trials.value (jetAt v t) = physical 1 (v.W unit t) := rfl
lemma K_eq (h : CutModes f X Y) :
    Trials.K (graphJet (physical 1 f)) = physical 1 Y := Chart.k_cut h

lemma equation (h : v.Legal δ j a) (t : ℝ) (V : Line) :
    Trials.D V ((v.k t)^2) (jetAt v t) - (Trials.value (jetAt v t))^2 =
      physical 1 (v.trueR V t) := by
  have hm := h.modes t
  unfold Trials.D
  rw [jet_value,jetAt,K_eq hm]
  ext p
  simp only [graphJet,hm.xx_phys,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,Pi.pow_apply,
    physical_apply,Panel.trueR,exactR,one_mul]
  split
  · rw [mul_div_cancel₀ _ (by norm_num : (9:ℝ) ≠ 0)]
    ring
  ring

lemma on_strip {F : Field} (hf : L2Cell (some tau) F) :
    Wall.L Trials.strip F :=
  hf.mono_measure (Measure.restrict_mono_set volume (show Trials.strip ⊆ region (some tau) from fun p hp =>
    ⟨hp.2.1,hp.2.2.trans (by unfold tau; linarith [pi_pos])⟩))

theorem residual (hv : IsUpper V) (h : v.Legal δ j a) (hb : Tight v δ) (ht : |t| ≤ 1) :
    let R := Trials.D V ((v.k t)^2) (jetAt v t) - (Trials.value (jetAt v t))^2
    MemLp R 2 (volume.restrict Trials.strip) ∧ Trials.N R < δ^2/400 := by
  simp only [equation h]
  refine ⟨on_strip (Chart.mass (v.trueR_cont hv t)),?_⟩
  have hh : 0 < δ := lt_of_lt_of_le (by norm_num) h.gap
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  rw [trial_avg (v.trueR_cont hv t) (mirror_R (h.modes t).toModes V (v.k t))]
  exact strict_error hv h hb ht

end Tangential.Certificate.TrialBound
