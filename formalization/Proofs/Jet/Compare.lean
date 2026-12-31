module
public import Proofs.Jet.Shield

@[expose] public noncomputable section
namespace Tangential.Wall.Jet
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {δ h a C D : ℝ} {B f V : Field} {n : ℕ}

lemma upper (hp : 0 < h) (hd : 0 < δ) (ha : 0 < a)
    (hf : ContDiff ℝ 2 f) (hb : ContDiff ℝ 2 B)
    (hz : ∀ z, 0 ≤ B z) (hl : ∀ z, lap B z ≤ a * B z)
    (hv : ∀ z, h * ‖z‖ ≤ δ → 2*a ≤ V z)
    (he : ∀ z, h * ‖z‖ ≤ δ → -(a*B z) ≤ lap f z - V z * f z)
    (ho : ∀ z, h * ‖z‖ = δ → f z ≤ B z) :
    ∀ z, h * ‖z‖ ≤ δ → f z ≤ B z := by
  have hi (z : Pt) : z ∈ Metric.closedBall (0:Pt) (δ/h) ↔ h * ‖z‖ ≤ δ := by
    rw [Metric.mem_closedBall,dist_zero_right,le_div_iff₀' hp]
  obtain ⟨x,hx,hm⟩ := (isCompact_closedBall (0:Pt) (δ/h)).exists_isMaxOn
    ⟨0,(hi 0).mpr (by simpa using hd.le)⟩ (hf.sub hb).continuous.continuousOn
  have hc := (hi _).mp hx
  suffices ht : (f-B) x ≤ 0 from fun z h => sub_nonpos.mp ((hm ((hi z).mpr h)).trans ht)
  by_contra! ht
  have hgt := sub_pos.mp ht
  have hl' : h * ‖x‖ < δ := hc.lt_of_ne fun heq => hgt.not_ge (ho _ heq)
  have hn : x ∈ Metric.ball (0:Pt) (δ/h) := by
    rwa [Metric.mem_ball,dist_zero_right,lt_div_iff₀' hp]
  have ht' := lap_nonpos (hf.sub hb).continuous.continuousAt
    (hm.isLocalMax (Metric.closedBall_mem_nhds_of_mem hn))
  change lap (f-B) x ≤ 0 at ht'
  rw [lap_sub hf.contDiffAt hb.contDiffAt] at ht'
  have hm' := mul_le_mul_of_nonneg_right (hv x hc) ((hz x).trans hgt.le)
  linarith only [ht',hl x,hm',he x hc,mul_lt_mul_of_pos_left hgt ha]

lemma shield_compare (hp : 0 < h) (hd : 0 < δ) (ha : 0 < a) (hc : 0 < C)
    (hn : 2 ≤ D) (hk : cost n ≤ a * D)
    (hf : ContDiff ℝ 2 f) (hv : ∀ z, h * ‖z‖ ≤ δ → 2*a ≤ V z)
    (he : ∀ z, h * ‖z‖ ≤ δ → |lap f z - V z * f z| ≤ a*C*W z ^ n)
    (ho : ∀ z, h * ‖z‖ = δ → |f z| ≤ C * W z ^ n) :
    ∀ z, h * ‖z‖ ≤ δ → |f z| ≤ C * shield n D z := by
  let B := C • shield n D
  have hb : ContDiff ℝ 2 B := (c2 (shield_smooth n D)).const_smul C
  have hz (z) : C*W z ^ n ≤ B z := mul_le_mul_of_nonneg_left (shield_lower hn n z) hc.le
  have hn' (z) : 0 ≤ B z := (mul_nonneg hc.le (pow_nonneg (pos z).le _)).trans (hz z)
  have hl (z) : lap B z ≤ a * B z := by
    rw [show B = C • shield n D from rfl,lap_smul,Pi.smul_apply,Pi.smul_apply,
      smul_eq_mul,smul_eq_mul,mul_left_comm a]
    exact mul_le_mul_of_nonneg_left (shield_lap ha hn hk z) hc.le
  have hL (z) (hh : h * ‖z‖ ≤ δ) := abs_le.mp ((he z hh).trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hz z) ha.le : a*C*W z ^ n ≤ a*B z))
  intro z hh
  refine abs_le.mpr ⟨neg_le.mp ?_,upper hp hd ha hf hb hn' hl hv (fun x hx => (hL x hx).1)
    (fun x hx => (le_abs_self _).trans ((ho x hx).trans (hz x))) z hh⟩
  refine upper hp hd ha hf.neg hb hn' hl hv ?_
    (fun x hx => (neg_le_abs _).trans ((ho x hx).trans (hz x))) z hh
  intro x hx
  erw [lap_neg f,Pi.neg_apply]
  linarith only [(hL x hx).2]

end Tangential.Wall.Jet
