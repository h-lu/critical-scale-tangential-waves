module
public import Proofs.Automatic.Product

@[expose] public noncomputable section
namespace Tangential.Wall.Automatic
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {K δ ε : ℝ} {v F : Field}

theorem Ready.impossible (b : Ready K δ ε v F) {k : ℝ} (hk : 0 < k)
    (h₁ : radius^2*δ + expense K ε ≤ k*(radius/2)) (h₂ : k*(2*K) < radius^2) :
    False := by
  have hu : ContDiff ℝ 2 (trial v) := c2 (cut_reg.mul (b.reg.add level_reg))
  have hw : ContDiff ℝ 2 (test v) := c2 (diff_reg b.reg _)
  have hr := ratio_bound (r:=radius) (V:=potential v) (ε:=ε) hk hu hw
    (fun _ hz => b.test_pos hz)
    (fun _ hz => (half_pos radius_pos).trans_le (b.test_strict hz))
    (fun z hz => by rw [trial,Pi.mul_apply,cut,Pi.sub_apply,hz,sub_self,zero_mul])
    (fun _ hz => (b.trial_bound hz).trans (h₁.trans (mul_le_mul_of_nonneg_left
      (b.test_strict hz) hk.le)))
  have h₃ := hr.trans_lt ((mul_le_mul_of_nonneg_left
    (b.test_upper (by simpa using sq_nonneg radius)) hk.le).trans_lt h₂)
  simp only [trial,Pi.mul_apply,cut,Pi.sub_apply,rad2_self,sub_zero,Pi.add_apply,level,bend_zero,
    Prod.fst_zero,add_zero] at h₃
  linarith only [h₃,mul_nonneg (sq_nonneg radius) b.high]

variable {g : Geometry} {A : ℝ → Field} {a C : ℝ} {c : Cells}

lemma OuterScale.ready (s : OuterScale g A a C) (hd : 0 < δ) (ht : δ ≤ margin/8) :
    ∀ᶠ n in atTop, Ready (s.L+3) δ (s.ε n) (s.v n) (s.coef n) := by
  have hu : δ ≤ 1 := ht.trans (by norm_num [margin])
  have hv := (s.ε_limit.pow 2).mul_const (4*((s.L+3+2)/margin^2))
  have hw := s.ε_limit.mul_const (4*((cost (s.L+3)+1)/margin^2))
  simp only [zero_pow (by decide : 2 ≠ 0),zero_mul] at hv hw
  have he : (0:ℝ) < 1/8 := by norm_num
  filter_upwards [s.caps hd hu,s.ε_limit.eventually (ge_mem_nhds he),
    hv.eventually (gt_mem_nhds (div_pos margin_pos (by norm_num : (0:ℝ) < 4))),
    hw.eventually (gt_mem_nhds he)] with n h₁ h₂ h₃ h₄
  exact ⟨h₁,ht,h₂,h₃,h₄⟩

theorem OuterScale.impossible (s : OuterScale g A a C) : False := by
  let K := s.L+3
  have hK : 0 < K := add_pos s.lp (by norm_num)
  let k := radius^2 / (4*K)
  have hr := radius_pos
  have hk : 0 < k := by unfold k;positivity
  have h₁ : k*(2*K) < radius^2 := by
    unfold k
    field_simp
    linarith only [sq_pos_of_pos hr]
  let δ := min (margin/8) (k*(radius/4)/radius^2)
  have hd : 0 < δ := lt_min (div_pos margin_pos (by norm_num)) (by positivity)
  have ht := s.ready hd (min_le_left ..)
  have h₂ : radius^2*δ ≤ k*(radius/4) :=
    (le_div_iff₀' (sq_pos_of_pos hr)).mp (min_le_right ..)
  have he : Tendsto (fun n => expense K (s.ε n)) atTop (𝓝 0) := by
    simpa [expense] using ((s.ε_limit.pow 2).mul_const (4*(K+2))).add
      (s.ε_limit.mul_const (4*(cost K+1)))
  obtain ⟨n,hn,hh⟩ := (ht.and (he.eventually (ge_mem_nhds
    (by positivity : 0 < k*(radius/4))))).exists
  exact hn.impossible hk (by change radius^2*δ + expense K (s.ε n) ≤ _;linarith only [hh,h₂]) h₁

theorem exclusion (hg : g.Admissible) (hb : c.AmplitudeBound) (hl : g.Localization c A)
    {B : ℝ} (hB : g.Bmax c < B) : Gap g A a C B := by
  by_contra hn
  obtain ⟨s⟩ := drift_of_bad hl hb hg hB hn
  obtain ⟨w⟩ := s.outerScale
  exact w.impossible

end Tangential.Wall.Automatic
