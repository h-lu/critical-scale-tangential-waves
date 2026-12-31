module
public import Proofs.CapClose.Reference

/-! From the physical sup neighborhood to uniform position and momentum control at the central profile. -/
@[expose] public noncomputable section
namespace Tangential.CapClose
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild Tangential.Geometry Wall CapField CapOrbit CapDrift CapSpace WaveTubeJets

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {p q : PhasePath.Point} {α β K D B C e R L ε I₁ : ℝ} {u v f w F G : Field}
    {X Y z : Pt} {i j k m : ℕ}

def diff0 (d : Built g c A I₀) (h : ℝ) (f : Field) :=
  value d h f - free d h 0 0

lemma diff0_reg (hh : d.Valid h) (hf : ContDiffOn ℝ ∞ f g.closed) :
    ContDiff ℝ ∞ (diff0 d h f) :=
  (reg hh hf).sub (free_reg (center hh) 0)

lemma diff0_small (d : Built g c A I₀) (hl : g.Localization c A) (hb : 0 < B) (he : 0 < e) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ f, Bounded g A B h f → near d h f e →
      ∀ x, |diff0 d h f x| ≤ e := by
  have hr : (0:ℝ) < 1/3 := by norm_num
  obtain ⟨L,hL,hv⟩ := (value_decay d hl hb).away hr 1
  obtain ⟨C,hC,hc⟩ := CapOrbit.decay d
  obtain ⟨D,hD,hd⟩ := exp_away one_pos hr 1
  have ht : ∀ᶠ h in 𝓝[>] (0:ℝ), (L+C*D)*h ≤ e :=
    ((continuousAt_id.const_mul (L+C*D)).continuousWithinAt.eventually (ge_mem_nhds (by simpa)))
  filter_upwards [hv,hc,ht,d.valid,upper_sol d] with h hv hc ht hh hu f hf hn x
  rw [diff0,Pi.sub_apply]
  rcases lt_or_ge |√h*x.2| (1/3) with hx|hx
  · rw [(before d hx f).eq_of_nhds,← inner hh hx]
    exact hn.bound hh (hf.smooth d.geo hu) _ (subset_closure
      (loc d.geo (inside hh (hx.le.trans (by norm_num)))))
  rw [free_zero]
  have ha := hc (h*x.1) 0 (PhaseDisk.act_zero.trans_le d.range.1.le) x.2
  have hz := add_le_add (hv f hf x hx) (ha.trans (mul_le_mul_of_nonneg_left (hd h hh.1 _ hx) hC.le))
  rw [pow_one,← mul_assoc,← add_mul] at hz
  exact (abs_sub ..).trans (hz.trans ht)

lemma diff0_second (d : Built g c A I₀) (hb : 0 < B) :
    ∃ K > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ f, Bounded g A B h f →
      ∀ x, |dx (dx (diff0 d h f)) x| ≤ K := by
  obtain ⟨C,hC,hc⟩ := time_jets d hb 2
  obtain ⟨D,hD,hd⟩ := CapOrbit.jets d 2 0
  refine ⟨C+D,by positivity,?_⟩
  filter_upwards [hc,hd,d.valid,upper_sol d] with h hv hw hh ha f hf x
  have hu := reg hh (hf.smooth d.geo ha)
  have he := free_reg (center hh) 0
  have ht := mixed_sub hu he 2 0
  simp only [next_x,mixed_zero] at ht hv hw
  rw [diff0,ht,Pi.sub_apply]
  exact (abs_sub ..).trans (add_le_add (hv f hf x) (hw 0 (center hh) 0 x))

lemma short_time (hu : ContDiff ℝ ∞ u) (hK : 0 ≤ K)
    (hk : ∀ x, |dx (dx u) x| ≤ K) (hw : 0 < a) (hw' : a ≤ 1)
    (he : ∀ x, |u x| ≤ a^2) (x : Pt) :
    |dx u x| ≤ (K+2)*a := by
  have ht := PhaseDecay.short (M:=K) (B:=1) one_pos hw hw'
    (fun t _ => derivative hu true x t)
    (fun t _ => ⟨_,derivative (dx_smooth hu) true x t,hk _⟩)
    (fun t _ => by rw [one_mul]; exact he _) hK
  simpa only [ray,step,add_zero,mul_one,div_one,Prod.mk.eta] using ht

lemma diff0_mom (hh : d.Valid h) (hf : ContDiffOn ℝ ∞ f g.closed) (t s : ℝ) :
    (gap d h f t 0).2 s = dx (diff0 d h f) (t,s) / metric d h (t,s) := by
  change momentum (metric d h) (value d h f) (t,s) -
    d.approx.momentum g h (1,h*t,s,0) = _
  rw [← central_mom hh (t,s),diff0,dx_sub ((reg hh hf).differentiable (by simp))
    ((free_reg (center hh) _).differentiable (by simp)),Pi.sub_apply,sub_div]
  rfl

lemma central (d : Built g c A I₀) (hl : g.Localization c A) (hb : 0 < B) (he : 0 < e) :
    ∃ η > 0, η ≤ 1 ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ f, Bounded g A B h f → near d h f η →
      ∀ t s, |(gap d h f t 0).1 s| ≤ e ∧ |(gap d h f t 0).2 s| ≤ e := by
  obtain ⟨K,hK,hk⟩ := diff0_second d hb
  let a := min (min 1 e) (e/2/(K+2))
  have ha : 0 < a := by unfold a; positivity
  have h₁ : a ≤ 1 := (min_le_left ..).trans (min_le_left ..)
  have h₂ : a^2 ≤ a := by simpa only [sq] using mul_le_of_le_one_right ha.le h₁
  have h₃ : a ≤ e := (min_le_left ..).trans (min_le_right ..)
  have h₄ : (K+2)*a ≤ e/2 := (le_div_iff₀' (by positivity)).mp (min_le_right ..)
  refine ⟨a^2,by positivity,h₂.trans h₁,?_⟩
  filter_upwards [hk,diff0_small d hl hb (pow_pos ha 2),d.valid,upper_sol d]
    with h hk hs hh hu f hf hn t s
  have hv := hf.smooth d.geo hu
  have hx := hs f hf hn
  have he' := hx (t,s)
  rw [diff0,Pi.sub_apply,free_zero] at he'
  refine ⟨he'.trans (h₂.trans h₃),?_⟩
  rw [diff0_mom hh hv,abs_div,abs_of_pos (metric_pos hh _),div_le_iff₀ (metric_pos hh _)]
  exact (short_time (diff0_reg hh hv) hK.le (hk f hf) ha h₁ hx _).trans
    (h₄.trans (by linarith only [mul_le_mul_of_nonneg_left (metric_min hh (t,s)) he.le]))

end Tangential.CapClose
