module
public import Proofs.WaveTrial.Phase

/-! Uniform exterior barriers on the domain and cylinder for the very same root and trial. -/
@[expose] public noncomputable section
namespace Tangential.WaveTrial
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild CylPath CylStrip TubeMeasure WaveTube CylColumns CylSize

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {M V f u v w F G : Field} {C B D T L R e ε l μ γ : ℝ} {p : Pt} {i j : ℕ}

variable {b : CircleFamily}


lemma bounded (d : Built g c A I₀) :
    ∃ K > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ I n, Circuit d h 1 I n →
      ∀ δ x, |trial d h I δ x| ≤ K := by
  obtain ⟨B,hB⟩ := (PhaseSeries.compact_support d.inner).exists_bound_of_continuous d.inner.1.continuous
  obtain ⟨C,hC,hb⟩ := wave_bound d
  refine ⟨(|B|+1)*C,by positivity,?_⟩
  filter_upwards [hb] with h hw I n z δ x
  by_cases hx : x ∈ zone g
  · obtain ⟨p,hp,rfl⟩ := represent d.geo z.pos hx
    rw [value z δ hp,long,Pi.mul_apply,abs_mul]
    exact mul_le_mul ((hB _).trans ((le_abs_self B).trans (by linarith)))
      (hw _ _ z.toPath _ _) (abs_nonneg _) (by positivity)
  rw [trial,off ⟨d.geo,z.pos⟩ hx,abs_zero]
  positivity

lemma scaled_abs (hh : 0 < h) (s : ℝ) : |h*s| = √h*|√h*s| := by
  rw [abs_mul,abs_mul,abs_of_pos hh,abs_of_nonneg (sqrt_nonneg _),← mul_assoc,mul_self_sqrt hh.le]

lemma growth_threshold (ha : 0 < a) (C : ℝ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ r, √h/8 ≤ r → C ≤ a*(r/h) := by
  have ht : Tendsto (fun h : ℝ => C * √h) (𝓝[>] 0) (𝓝 0) := by
    simpa using CylFlat.sqrt_lim.const_mul C
  filter_upwards [self_mem_nhdsWithin,ht.eventually (gt_mem_nhds (show 0 < a/8 by positivity))]
    with h hh hb r hr
  rw [← mul_div_assoc,le_div_iff₀ (show 0 < h from hh)]
  have hm := mul_le_mul_of_nonneg_right (show C * √h ≤ a/8 from le_of_lt hb) (sqrt_nonneg h)
  rw [mul_assoc,mul_self_sqrt (show 0 ≤ h from le_of_lt hh)] at hm
  exact hm.trans (by linarith only [mul_le_mul_of_nonneg_left hr ha.le])

structure Guard (d : Built g c A I₀) (h I δ K : ℝ) : Prop where
  reg : ContDiffOn ℝ ∞ (state d h I δ) g.closed
  size : ∀ x ∈ g.closed, -K ≤ potential d h I δ x ∧ potential d h I δ x ≤ K/h
  domain : ∀ x ∈ g.closed, √h/8 ≤ g.distCurve x → 2 ≤ potential d h I δ x
  cylinder : ∀ x : Pt, 1/8 ≤ |√h*x.1| → 2 ≤ pot d h 1 I δ x

lemma guards (d : Built g c A I₀) :
    ∃ K > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ I n, Circuit d h 1 I n → ∀ δ, Guard d h I δ K := by
  obtain ⟨a,C,ha,hC,hb⟩ := d.upper.1
  obtain ⟨B,hB,hf⟩ := bounded d
  obtain ⟨L,hL⟩ := d.geo.compact.exists_bound_of_continuousOn d.geo.2.2.2.2.2.1.continuousOn
  obtain ⟨e,he,hd⟩ := Wall.Decay.distance_lower d.geo
  obtain ⟨u,D,hu,hD,hg⟩ := growth d
  refine ⟨2*(C*(1+|L|)+B),by positivity,?_⟩
  filter_upwards [Wall.small_iff.mp hb,hf,hg,growth_threshold (mul_pos ha he) (B+1),
    growth_threshold hu (D+2)] with h hs ht hv hm hn I n z δ
  have hh := z.pos
  have hw := ht I n z δ
  have hr := hs.2.2.2.2.1
  constructor
  · exact hs.2.1.sub (((test z δ).1.contDiffOn).const_smul h)
  · intro x hx
    rw [physical_eq d hh]
    obtain ⟨hl,hk⟩ := hr x hx
    obtain ⟨ht₁,ht₂⟩ := abs_le.mp (hw x)
    constructor
    · linarith only [hl,ht₂,show 0 < a*(1+|g.q x|/h) by positivity,show 0 < C*(1+|L|) by positivity]
    rw [le_div_iff₀ hh]
    have ha' := mul_le_mul_of_nonneg_right hk hh.le
    rw [mul_assoc,add_mul,one_mul,div_mul_cancel₀ _ hh.ne'] at ha'
    have hp := (hL x hx).trans (le_abs_self L)
    rw [Real.norm_eq_abs] at hp
    have hq := mul_le_mul_of_nonneg_left (add_le_add z.valid.2.1 hp) hC.le
    linarith only [ha',hq,mul_le_mul_of_nonneg_right ht₁ hh.le,
      mul_le_mul_of_nonneg_left z.valid.2.1 hB.le]
  · intro x hx hg'
    rw [physical_eq d hh]
    have hl := hm _ hg'
    rw [mul_assoc,← mul_div_assoc e] at hl
    have hj := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hd x hx) hh.le) ha.le
    linarith only [hl,hj,(hr x hx).1,(abs_le.mp (hw x)).2,ha]
  · intro x hx
    have hk := hn |h*x.1| (by
      rw [scaled_abs hh]
      linarith only [mul_le_mul_of_nonneg_left hx (sqrt_nonneg h)])
    rw [abs_mul,abs_of_pos hh,mul_div_cancel_left₀ _ hh.ne'] at hk
    linarith only [hk,(hv 1 I z.toPath δ x).1]

end Tangential.WaveTrial
