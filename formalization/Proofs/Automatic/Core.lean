module
public import Proofs.Automatic.High

@[expose] public noncomputable section
namespace Tangential.Wall.Automatic
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {S : Set Pt} {r K d : ℝ} {P w : Field} {x z : Pt}

def amount (K d : ℝ) : ℝ := (fraction K * (d/2))^2 *
  volume.real (Metric.ball (0:Pt) 1) * (1/4)^3

lemma amount_pos (hk : 0 < K) (hd : 0 < d) : 0 < amount K d := by
  have hh : 0 < volume.real (Metric.ball (0:Pt) 1) := ENNReal.toReal_pos
    (Metric.measure_ball_pos volume _ one_pos).ne' (measure_lt_top_mono Metric.ball_subset_closedBall (isCompact_closedBall _ _).measure_lt_top).ne
  have hi := fraction_pos hk
  unfold amount
  positivity

lemma State.core (s : State S r P w) (hd : 0 < d) (hd' : d ≤ 1)
    (hi : Metric.closedBall x (d*r) ⊆ S) (hk : 0 < K)
    (hb : ∀ y ∈ Metric.closedBall x (d*r), P y ≤ K) (hx : 1/2 ≤ w x) :
    Core S r w x (amount K d) := by
  have hr := s.radius
  let l := d/2*r
  have hp : 0 < l := by unfold l; positivity
  have he : 2*l = d*r := by unfold l;ring
  have h₁ := s.high_ball hp (he.trans_le (mul_le_of_le_one_left hr.le hd'))
    (x:=x) (by rwa [he]) hk (by rwa [he]) hx
  have h₂ : fraction K*l ≤ d*r := by
    rw [← he]
    exact mul_le_mul_of_nonneg_right (by linarith [fraction_lt hk]) hp.le
  let B := Metric.closedBall x (fraction K*l)
  have hs : B ⊆ S := (Metric.closedBall_subset_closedBall h₂).trans hi
  have ht : B ⊆ S ∩ Metric.closedBall x r :=
    subset_inter hs (Metric.closedBall_subset_closedBall
      (h₂.trans (mul_le_of_le_one_left hr.le hd')))
  have hi' : IntegrableOn (fun _ => (1/4:ℝ)^3) B :=
    (s.dom.integrable_cont continuousOn_const).mono_set hs
  have hm := setIntegral_mono_on hi' (s.cubic_int.mono_set hs)
    Metric.isClosed_closedBall.measurableSet (fun y hy =>
      pow_le_pow_left₀ (by norm_num : 0 ≤ (1/4:ℝ)) (h₁ y hy) 3)
  have hn : 0 ≤ᵐ[volume.restrict (S ∩ Metric.closedBall x r)] (fun y => w y^3) :=
    s.cubic_nonneg.filter_mono (ae_mono (Measure.restrict_mono inter_subset_left le_rfl))
  refine le_trans (le_trans (le_of_eq ?_) hm) (setIntegral_mono_set
    (s.cubic_int.mono_set inter_subset_left) hn (Eventually.of_forall fun _ => @ht _))
  unfold B
  rw [setIntegral_const,smul_eq_mul,Measure.addHaar_real_closedBall volume _
    (mul_pos (fraction_pos hk) hp).le]
  simp only [Pt,Module.finrank_prod,Module.finrank_self,amount,l]
  ring

lemma Collar.core (b : Collar S) (s : State S r P w) (hr : r ≤ b.small)
    (hz : z ∈ closure S) (hw : w z = 1) (hk : 0 < K)
    (hb : ∀ y ∈ S, P y ≤ K) :
    ∃ x ∈ S, Core S r w x (amount K b.depth) := by
  obtain ⟨x,hx,hi⟩ := b.high s hr hz hw
  exact ⟨x,hi (Metric.mem_closedBall_self (mul_pos b.dp s.radius).le),
    s.core b.dp b.du hi hk (fun _ hy => hb _ (hi hy)) hx⟩

end Tangential.Wall.Automatic
