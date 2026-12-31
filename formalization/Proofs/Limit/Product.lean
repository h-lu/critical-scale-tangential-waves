module
public import Proofs.Limit.Mass

/-! Products and moving projections for strongly convergent representatives. -/
public noncomputable section
namespace Tangential
open Filter Set MeasureTheory Galerkin
open scoped Topology
variable {t : Option ℝ} {F G : ℕ → Field} {f g : Field} {C : ℝ}

lemma InMass.mul_bounded (h : InMass t F f) (hg : ∀ n, Continuous (G n))
    (hb : ∀ n x, |G n x| ≤ C) (hu : TendstoUniformly G g atTop) :
    InMass t (fun n => G n * F n) (g*f) := by
  have hp : 0 ≤ C := (abs_nonneg _).trans (hb 0 0)
  have hc := hu.continuous (Frequently.of_forall hg)
  have hl (x : Pt) : |g x| ≤ C :=
    le_of_tendsto' (hu.tendsto_at x).abs (fun n => hb n x)
  have hi (n : ℕ) := (massNorm_mul (h.l2 n) (hg n) (hb n)).1
  have hj := (massNorm_mul h.last hc hl).1
  apply InMass.of_norm hi hj
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ := (ε/2)/(massNorm t f+1)
  have h1 := massNorm_nonneg t f
  have hd : 0 < δ := by unfold δ; positivity
  have hs : δ * massNorm t f < ε/2 := by
    have ht := div_mul_cancel₀ (ε/2) (show massNorm t f+1 ≠ 0 by positivity)
    change δ*(massNorm t f+1) = ε/2 at ht
    linarith
  have h2 : Tendsto (fun n => C*massNorm t (F n-f)) atTop (𝓝 0) := by
    simpa only [mul_zero] using h.diff.const_mul C
  filter_upwards [h2.eventually (gt_mem_nhds (half_pos hε)),
    Metric.tendstoUniformly_iff.mp hu δ hd] with n hn hk
  have h3 (x : Pt) : |(G n-g) x| ≤ δ := by
    rw [Pi.sub_apply,← Real.dist_eq,dist_comm]; exact (hk x).le
  have hm := massNorm_mul ((h.l2 n).sub h.last) (hg n) (hb n)
  have hm' := massNorm_mul h.last ((hg n).sub hc) h3
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (massNorm_nonneg _ _),
    show G n * F n-g*f = G n*(F n-f) + (G n-g)*f by ring]
  exact (massNorm_add hm.1 hm'.1).trans_lt (by linarith only [hm.2,hm'.2,hn,hs])

namespace Galerkin.Frame
variable {c : Cells} {T : ℝ} (b : Frame c T) {s : ℕ → Finset Index}

lemma project_limit (hs : Tendsto s atTop atTop) (hf : L2Cell (some T) f) :
    InMass (some T) (fun n => b.proj (s n) f) f := by
  apply InMass.of_norm (fun n => (b.regular_proj (s n) f).base.l2) hf
  have he (u : Finset Index) : N T (b.proj u f-f) = N T (f-b.proj u f) := by
    rw [N,← massNorm_dist (b.regular_proj u f).base.l2 hf,dist_comm,massNorm_dist]
  simp_rw [show ∀ n, massNorm (some T) (b.proj (s n) f-f) = N T (f-b.proj (s n) f)
    from fun n => he (s n)]
  exact (b.convergence hf).comp hs

lemma proj_sub (s : Finset Index) (hf : L2Cell (some T) f) (hg : L2Cell (some T) g) :
    b.proj s (f-g) = b.proj s f - b.proj s g := by
  rw [proj,proj,proj,← map_sub]
  congr 1
  ext i
  exact pair_sub hf hg (b.basis.l2 _)

lemma moving_limit (hs : Tendsto s atTop atTop) (h : InMass (some T) F f) :
    InMass (some T) (fun n => b.proj (s n) (F n)) f := by
  have he := b.project_limit hs h.last
  apply InMass.of_norm (fun n => (b.regular_proj _ _).base.l2) h.last
  apply squeeze_zero (fun _ => massNorm_nonneg _ _) _ (by simpa using h.diff.add he.diff)
  intro n
  have hh := b.proj_norm (s n) ((h.l2 n).sub h.last)
  rw [b.proj_sub _ (h.l2 n) h.last] at hh
  apply le_trans _ (add_le_add_left hh (massNorm (some T) (b.proj (s n) f-f)))
  simpa only [sub_add_sub_cancel] using massNorm_add
    (((b.regular_proj (s n) (F n)).base.l2).sub (he.l2 n)) ((he.l2 n).sub h.last)

end Galerkin.Frame
end Tangential

