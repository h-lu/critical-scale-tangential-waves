module
public import Proofs.Arc.Sign
public import Proofs.Upper.Selection

@[expose] public noncomputable section
namespace Tangential.Wall.Decay
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

open Arc

lemma cauchy (p q : Pt) : dot2 p q ≤ mag p * mag q := by
  apply le_of_sq_le_sq _ (mul_nonneg (mag_nonnegative _) (mag_nonnegative _))
  rw [mul_pow,mag_sq,mag_sq,dot2]
  linarith only [sq_nonneg (p.1*q.2 - p.2*q.1)]

lemma triangle (p q : Pt) : mag (p+q) ≤ mag p + mag q := by
  apply le_of_sq_le_sq _ (add_nonneg (mag_nonnegative _) (mag_nonnegative _))
  have h : mag (p+q)^2 = mag p^2 + 2*dot2 p q + mag q^2 := by
    simp only [mag_sq,dot2,Prod.fst_add,Prod.snd_add]
    ring
  linarith only [h,cauchy p q]

variable {g : Geometry}

lemma distance_triangle (hg : g.Admissible) (x y : Pt) :
    g.distCurve x - g.distCurve y ≤ 2*dist x y := by
  obtain ⟨t,he,_⟩ := hg.frame.nearest y
  have ht := triangle (x-y) (y-g.γ t)
  rw [sub_add_sub_cancel,he] at ht
  rw [dist_eq_norm]
  linarith only [ht,mag_le_norm (x-y),hg.frame.distance_le x t]

lemma distance_cont (hg : g.Admissible) : Continuous g.distCurve := by
  apply LipschitzWith.continuous (K:=2)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq,abs_le]
  norm_num
  exact ⟨by rw [dist_comm];linarith only [distance_triangle hg y x],by linarith only [distance_triangle hg x y]⟩

lemma distance_zero (hg : g.Admissible) {x : Pt} (hx : x ∈ g.curve) :
    g.distCurve x = 0 := by
  obtain ⟨t,rfl⟩ := hg.curve_eq ▸ hx
  exact le_antisymm (by simpa [mag,dot2] using hg.frame.distance_le (g.γ t) t)
    (hg.frame.distance_nonneg _)

lemma distance_bound (hg : g.Admissible) :
    ∃ D : ℝ, 0 < D ∧ ∀ x ∈ g.closed, g.distCurve x ≤ D := by
  obtain ⟨D,hD⟩ := hg.compact.exists_bound_of_continuousOn (distance_cont hg).continuousOn
  exact ⟨max 1 D,one_pos.trans_le (le_max_left ..),fun x hx =>
    (le_abs_self _).trans ((hD _ hx).trans (le_max_right ..))⟩

lemma exterior (hg : g.Admissible) {R : ℝ} (hR : 0 < R) :
    ∃ a : ℝ, 0 < a ∧ ∀ x ∈ g.closed, R ≤ g.distCurve x → a ≤ |g.q x| := by
  have hc := hg.compact.inter_right (isClosed_le (continuous_const (y:=R)) (distance_cont hg))
  obtain ⟨a,ha,hs⟩ := Barrier.compact_positive hc
    (hg.smooth_q.continuousOn.abs.mono inter_subset_left) (by
      rintro x ⟨hx,h⟩
      refine abs_pos.mpr fun hz => ?_
      exact hR.not_ge (le_trans h (distance_zero hg ⟨hx,hz⟩).le))
  exact ⟨a,ha,fun _ hx h => hs _ ⟨hx,h⟩⟩

lemma distance_lower (hg : g.Admissible) :
    ∃ a : ℝ, 0 < a ∧ ∀ x ∈ g.closed, a*g.distCurve x ≤ |g.q x| := by
  obtain ⟨a,R,ha,hR,hb⟩ := hg.frame.band
  obtain ⟨D,hD,hd⟩ := distance_bound hg
  obtain ⟨c,hc,hf⟩ := exterior hg hR
  refine ⟨min a (c/D),lt_min ha (div_pos hc hD),fun x hx => ?_⟩
  rcases lt_or_ge (g.distCurve x) R with h|h
  · obtain ⟨t,r,he,hr⟩ := hg.frame.represent x
    have ht := (hb t r (hr.trans_lt h)).2.2.1
    rw [← he,hr] at ht
    exact (mul_le_mul_of_nonneg_right (min_le_left ..) (hg.frame.distance_nonneg x)).trans ht
  have hv := mul_le_mul (min_le_right a (c/D)) (hd x hx)
    (hg.frame.distance_nonneg _) (div_pos hc hD).le
  rw [div_mul_cancel₀ _ hD.ne'] at hv
  exact hv.trans (hf x hx h)

end Tangential.Wall.Decay
