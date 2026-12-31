module
public import Proofs.Automatic.Rayleigh

@[expose] public noncomputable section
namespace Tangential.Wall.Automatic
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {g : Geometry} {A : ℝ → Field} {a C m c : ℝ}

lemma core_away (hg : g.Admissible) (hC : 0 < C) (hm : 0 < m) (hc : 0 < c) :
    ∃ t : ℝ, 0 < t ∧ ∀ b : Peak g A a C, b.h ≤ t → m ≤ b.M →
      ∀ x, Core g.Ω b.r b.w x c →
        t ≤ g.distCurve x ∧ b.h * g.eigenvalue b.h b.u 1 ≤ -t := by
  obtain ⟨R,q,hR,hq,he⟩ := Peak.core_pair (g:=g) (A:=A) (a:=a) (C:=C) hc
  obtain ⟨L,hL,hl⟩ := Blowup.q_upper hg
  have hr : 0 ≤ R := zero_le_one.trans hR
  have hh : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hu : Tendsto (fun t : ℝ => t + 2*(R*(t/Real.sqrt m))) (𝓝[>] 0) (𝓝 0) := by
    simpa using hh.add (((hh.div_const (Real.sqrt m)).const_mul R).const_mul 2)
  have hv : Tendsto (fun t : ℝ => 2*(L*(t + 2*(R*(t/Real.sqrt m)))+C*t)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((hu.const_mul L).add (hh.const_mul C)).const_mul 2
  have hqm := mul_pos hq hm
  obtain ⟨t,ht,h₁,h₂,h₃,h₄⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
    ((hh.eventually (gt_mem_nhds one_pos)).and ((hh.eventually (gt_mem_nhds hqm)).and
      ((hu.eventually (gt_mem_nhds hg.tubular.1)).and (hv.eventually (gt_mem_nhds hqm)))))).exists
  refine ⟨t,ht,fun b hb hM x hx => ?_⟩
  obtain ⟨⟨y,hy,hd,hp⟩,hs⟩ := he b _ hx
  have hi := mul_le_mul_of_nonneg_left hM hq.le
  refine ⟨?_,hs.le.trans (neg_le_neg (h₂.le.trans hi))⟩
  by_contra! hf
  have hyx := hd.trans (mul_le_mul_of_nonneg_left
    ((b.small_radius (hb.trans h₁.le) hm hM).trans
      (div_le_div_of_nonneg_right hb (Real.sqrt_nonneg _))) hr)
  have hdy : g.distCurve y ≤ t + 2*(R*(t/Real.sqrt m)) := by
    linarith only [hf,hyx,Decay.distance_triangle hg y x]
  have hqy := (hl y ⟨subset_closure hy,hdy.trans h₃.le⟩).trans
    (mul_le_mul_of_nonneg_left hdy hL)
  exact (hi.trans_lt hp).not_ge ((mul_le_mul_of_nonneg_left ((b.bound (subset_closure hy)).trans
    (add_le_add hqy (mul_le_mul_of_nonneg_left hb hC.le))) two_pos.le).trans h₄.le)

lemma chart_ball (d : Jet.Chart g) (x : Pt) (r : ℝ) (h : r + g.distCurve x ≤ d.δ) :
    Metric.closedBall x r ⊆ d.O := by
  obtain ⟨s,hs,_⟩ := d.geo.frame.nearest x
  intro y hy
  have hdist : dist x (g.γ s) ≤ g.distCurve x := by
    rw [dist_eq_norm]
    exact (norm_le_mag _).trans_eq hs
  have hu := (dist_triangle y x (g.γ s)).trans
    ((add_le_add (Metric.mem_closedBall.mp hy) hdist).trans h)
  rw [dist_eq_norm] at hu
  have hw := d.ok s 1 (y-g.γ s) zero_le_one (by rwa [one_mul])
  simpa [Blowup.move] using hw

lemma max_away (hg : g.Admissible) (hC : 0 < C) (hm : 0 < m) :
    ∃ t : ℝ, 0 < t ∧ ∀ b : Peak g A a C, b.h ≤ t → m ≤ b.M →
      ∀ x ∈ g.closed, b.w x = 1 → t ≤ g.distCurve x := by
  obtain ⟨K,hK,hb⟩ := potential_bound (A:=A) (a:=a) hg hC hm
  obtain ⟨t,ht,ha⟩ := core_away (A:=A) (a:=a) hg hC hm (amount_pos hK one_pos)
  obtain ⟨d⟩ := Jet.chart_exists hg
  have hd := d.positive
  let l := min (min 1 t) (min (d.δ/2) (d.δ/2*Real.sqrt m))
  refine ⟨l,by unfold l; positivity,fun b hh hl x _ hw => ?_⟩
  have h₁ := (min_le_left _ _ : l ≤ min 1 t)
  have h₂ := (min_le_right _ _ : l ≤ min (d.δ/2) (d.δ/2*Real.sqrt m))
  have hu := hh.trans (h₁.trans (min_le_left ..))
  have hr := (b.small_radius hu hm hl).trans
    ((div_le_iff₀ (Real.sqrt_pos.mpr hm)).mpr (hh.trans (h₂.trans (min_le_right ..))))
  by_contra! hf
  have hd' : b.r + g.distCurve x ≤ d.δ := by
    linarith only [hr,hf,h₂.trans (min_le_left ..)]
  have ho := (chart_ball d x b.r hd').trans d.inside
  have hi : Metric.closedBall x (1*b.r) ⊆ g.Ω := by rwa [one_mul]
  have hc := b.state.core one_pos le_rfl hi hK (fun y hy => by
    rw [b.p_val,div_le_iff₀ b.mp]
    exact (hb b hu y (subset_closure (hi hy))).trans (mul_le_mul_of_nonneg_left hl hK.le))
    (by rw [hw];norm_num)
  exact hf.not_ge ((h₁.trans (min_le_right ..)).trans
    (ha b (hh.trans (h₁.trans (min_le_right ..))) hl x hc).1)

end Tangential.Wall.Automatic
