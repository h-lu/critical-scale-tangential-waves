module
public import Proofs.SmoothLimit.Bounded

/-! Compact convergence and differentiation of pointwise limits on the plane. -/
@[expose] public noncomputable section
namespace Tangential.SmoothLimit
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Wall Wall.Blowup Rates

variable {F : ℕ → Field} {f u v : Field} {σ : ℕ → ℕ}

lemma Points.subseq (h : Points F f) (hs : Tendsto σ atTop atTop) : Points (F ∘ σ) f :=
  fun x => (h x).comp hs

lemma Bounded.loc (h : Bounded F) (hf : Points F f) :
    TendstoLocallyUniformlyOn F f atTop univ := by
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε x _
  obtain ⟨L,hL,hb⟩ := h.val.lip (fun n => c2 (h.smooth n)) h.laplace x
  let r := min 1 (ε/3/L)
  have hr : 0 < r := by unfold r; positivity
  refine ⟨Metric.ball x r,mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hr),?_⟩
  filter_upwards [hb,(Metric.tendsto_nhds.mp (hf x) (ε/3) (by positivity))] with n hn ht y hy
  have hxy : dist x y < r := by rw [dist_comm]; exact hy
  have hi := lt_min_iff.mp hxy
  have he := (hn y hi.1).trans_lt (show L*dist x y < ε/3 by
    rw [mul_comm]; exact (lt_div_iff₀ hL).mp hi.2)
  have hf' : dist (f x) (f y) ≤ L * dist x y :=
    le_of_tendsto ((hf x).dist (hf y)) (hb.mono fun m hm => hm y hi.1)
  have hu : L * dist x y < ε/3 := by rw [mul_comm]; exact (lt_div_iff₀ hL).mp hi.2
  exact (dist_triangle4 _ (f x) (F n x) _).trans_lt (by
    rw [dist_comm (f y) (f x),dist_comm (f x) (F n x)]
    linarith only [he,hf',ht,hu])

lemma Bounded.uniform (h : Bounded F) (hf : Points F f)
    {K : Set Pt} (hk : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x ∈ K, |F n x-f x| < ε := by
  have he := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hk).mp
    ((h.loc hf).mono (subset_univ _))
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp he ε hε] with n hn x hx
  rw [← Real.dist_eq,dist_comm]; exact hn x hx

lemma Bounded.deriv (h : Bounded F) (hf : Points F f)
    (hx : Points (fun n => dx (F n)) u) (hy : Points (fun n => dy (F n)) v) :
    ∀ p, HasFDerivAt f (Expansion.differential u v p) p := by
  let X₁ := (ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ)
  let X₂ := (ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have ha := X₁.uniformContinuous.comp_tendstoLocallyUniformlyOn (h.x.loc hx)
  have hb := X₂.uniformContinuous.comp_tendstoLocallyUniformlyOn (h.y.loc hy)
  exact fun p => hasFDerivAt_of_tendstoLocallyUniformlyOn isOpen_univ (ha.add hb)
    (fun n z _ => Expansion.actual ((h.smooth n).differentiable (by simp)) z)
    (fun z _ => hf z) (mem_univ p)

end Tangential.SmoothLimit

