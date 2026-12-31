module
public import Proofs.CapField.Localization

/-! Short-interval interpolation retains an exponential rate at each pure derivative order. -/
@[expose] public noncomputable section
namespace Tangential.CapField
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild Tangential.Geometry Wall Wall.Layer WaveTubeJets

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {p q : PhasePath.Point} {α β K D B C e R L ε I₁ : ℝ} {u v f w F G : Field}
    {X Y z : Pt} {i j k m : ℕ}

lemma ray_exp (ha : 0 < a) (b : Bool) (x : Pt) (ht : t ∈ Icc (0:ℝ) 1) :
    exp (-a * |(ray b x t).2|) ≤ exp a * exp (-(a/2) * |x.2|)^2 := by
  have hl : |x.2| ≤ |(ray b x t).2|+1 := by
    cases b
    · simpa only [ray,add_sub_cancel_right] using (abs_sub (x.2+t) t).trans
        (add_le_add le_rfl (show |t| ≤ 1 by rw [abs_of_nonneg ht.1]; exact ht.2))
    exact le_add_of_nonneg_right zero_le_one
  rw [sq,← exp_add,← exp_add,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left hl ha.le]

lemma Damped.next {F : ℝ → Field → Field} (hd : Damped g A B F) (b : Bool)
    (hs : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ f, Bounded g A B h f → ContDiff ℝ ∞ (F h f))
    (hm : ∃ M > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ f, Bounded g A B h f →
      ∀ x, |step b (step b (F h f)) x| ≤ M) :
    Damped g A B (fun h f => step b (F h f)) := by
  obtain ⟨a,C,ha,hC,hc⟩ := hd
  obtain ⟨M,hM,hb⟩ := hm
  refine ⟨a/2,M*1+2*(C*exp a)/1,by positivity,by positivity,?_⟩
  filter_upwards [hc,hb,hs] with h he hh hu f hf x
  have hv := hu f hf
  have ht : ContDiff ℝ ∞ (step b (F h f)) := by
    cases b
    · exact dy_smooth hv
    exact dx_smooth hv
  have hx := PhaseDecay.short (M:=M) (B:=C*exp a) one_pos
    (exp_pos (-(a/2)*|x.2|)) (exp_le_one_iff.mpr (by rw [neg_mul]; exact neg_nonpos.mpr (by positivity)))
    (fun t _ => derivative hv b x t) (fun t _ => ⟨_,derivative ht b x t,hh f hf _⟩)
    (fun t ht => by
      rw [mul_assoc]
      exact (he f hf _).trans (mul_le_mul_of_nonneg_left (ray_exp ha b x ht) hC.le)) hM.le
  rwa [show ray b x 0 = x from by cases b <;> simp [ray]] at hx

lemma time_decay (d : Built g c A I₀) (hl : g.Localization c A) (hb : 0 < B) (i : ℕ) :
    Damped g A B (fun h f => mixed (value d h f) i 0) := by
  induction i with
  | zero => simp only [mixed_zero]; exact value_decay d hl hb
  | succ i ih =>
    simp only [next_x]
    apply ih.next true
    · filter_upwards [d.valid,upper_sol d] with h hh ha f hf using
        mixed_smooth (reg hh (hf.smooth d.geo ha)) _ _
    simpa only [next_x,step] using time_jets d hb (i+1+1)

lemma normal_decay (d : Built g c A I₀) (hl : g.Localization c A) (hb : 0 < B) (i : ℕ) :
    Damped g A B (fun h f => mixed (value d h f) 0 i) := by
  induction i with
  | zero => simp only [mixed_zero]; exact value_decay d hl hb
  | succ i ih =>
    simp only [next_y]
    apply ih.next false
    · filter_upwards [d.valid,upper_sol d] with h hh ha f hf using
        mixed_smooth (reg hh (hf.smooth d.geo ha)) _ _
    simpa only [next_y,step] using normal_jets d hb (i+1+1)

lemma speed_decay (d : Built g c A I₀) (hl : g.Localization c A) (hb : 0 < B) :
    Damped g A B (fun h f => momentum (metric d h) (value d h f)) := by
  obtain ⟨a,C,ha,hC,hc⟩ := time_decay d hl hb 1
  refine ⟨a,2*C,ha,by positivity,?_⟩
  filter_upwards [hc,d.valid] with h he hh f hf x
  have ht := he f hf x
  rw [next_x,mixed_zero] at ht
  rw [momentum,Pi.div_apply,abs_div,abs_of_pos (metric_pos hh x),div_le_iff₀ (metric_pos hh x)]
  exact ht.trans (by nlinarith only [mul_le_mul_of_nonneg_left (metric_min hh x) (show 0 ≤ C * exp (-a*|x.2|) by positivity)])

end Tangential.CapField
