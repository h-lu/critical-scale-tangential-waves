module
public import Proofs.ModeCompact.Interior

/-! A compactness criterion for first jets from bounds on the values and Laplacians. -/
@[expose] public noncomputable section
namespace Tangential.ModeCompact
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Wall Wall.Blowup SmoothLimit

variable {F G : Solutions} {f u v : Field} {r K M ε : ℝ} {p : Pt}

lemma local_limit (hs : ∀ n, ContDiff ℝ 2 (F n)) (h : Limited F)
    (hl : Limited (fun n => lap (F n))) (hf : Points F f) :
    TendstoLocallyUniformlyOn F f atTop univ := by
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε x _
  obtain ⟨L,hL,hb⟩ := h.lip hs hl x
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

lemma difference (hs : ∀ n, ContDiff ℝ 2 (F n)) (h : Limited F)
    (hl : Limited (fun n => lap (F n))) (hf : Points F f) (x : Pt)
    (hε : 0 < ε) :
    ∃ N, ∀ m ≥ N, ∀ n ≥ N, ∀ p ∈ Metric.closedBall x 1,
      dist (dx (F m) p) (dx (F n) p) < ε ∧ dist (dy (F m) p) (dy (F n) p) < ε := by
  obtain ⟨K,hK,hb⟩ := hl _ (isCompact_closedBall x 2)
  let r := min 1 (ε/(3+2*K)/2)
  have hr : 0 < r := by unfold r; positivity
  have hr' : (3+2*K)*r < ε := (lt_div_iff₀' (by positivity : 0 < 3+2*K)).mp
    ((min_le_right ..).trans_lt (half_lt_self (by positivity)))
  have ht := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
    (isCompact_closedBall x 2)).mp ((local_limit hs h hl hf).mono (subset_univ _))
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (hb.and (Metric.tendstoUniformlyOn_iff.mp ht (r^2/2) (by positivity)))
  refine ⟨N,fun m hm n hn p hp => ?_⟩
  have he : ∀ z, dist z p ≤ r → |(F m - F n) z| ≤ r^2 ∧ |lap (F m - F n) z| ≤ 2*K := by
    intro z hz
    have hi : z ∈ Metric.closedBall x 2 := by
      rw [Metric.mem_closedBall] at hp ⊢
      exact (dist_triangle z p x).trans (by linarith only [hp,hz,min_le_left 1 (ε/(3+2*K)/2)])
    rw [Pi.sub_apply,lap_sub (hs m).contDiffAt (hs n).contDiffAt]
    constructor
    · rw [← Real.dist_eq]
      apply (dist_triangle _ (f z) _).trans
      rw [dist_comm (F m z)]
      linarith only [(hN m hm).2 z hi,(hN n hn).2 z hi]
    exact (abs_sub _ _).trans (by linarith only [(hN m hm).1 z hi,(hN n hn).1 z hi])
  have hu := interpolate (f:=F m - F n) ((hs m).sub (hs n)) hr (show 0 ≤ 2*K by positivity) he
  rw [dx_sub ((hs m).differentiable (by simp)) ((hs n).differentiable (by simp)),
    dy_sub ((hs m).differentiable (by simp)) ((hs n).differentiable (by simp)),
    Pi.sub_apply,Pi.sub_apply] at hu
  rw [Real.dist_eq,Real.dist_eq]
  exact ⟨hu.1.trans_lt hr',hu.2.trans_lt hr'⟩

end Tangential.ModeCompact
