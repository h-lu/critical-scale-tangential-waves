module
public import Proofs.SelectCell.Period

/-! A pointwise limit is differentiable where derivatives converge along all moving centers. -/
@[expose] public noncomputable section
namespace Tangential.SelectAverage
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild Tangential.Geometry CapField SelectStress SectionSample SelectCell

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {T K ε : ℝ} {u v f W : Field} {i j : ℕ} {C B β R : ℝ}
    {L Y Z₁ : Steps} {U D : Solutions} {φ : ℕ → ℕ} {H S : Line} {X : ℕ → Pt}

variable {F G : ℕ → Line}

lemma mv_distance {f g : Line} (hd : ∀ t, HasDerivAt f (g t) t)
    (ha : a ≠ b) :
    ∃ z ∈ uIcc a b, (f b-f a)/(b-a) = g z := by
  rcases ha.lt_or_gt with hab|hab
  · obtain ⟨z,hz,he⟩ := mv_step (fun x _ => hd x) hab
    rw [uIcc_of_le hab.le]
    exact ⟨z,Ioo_subset_Icc_self hz,by rw [he,mul_div_cancel_left₀ _ (sub_ne_zero.mpr ha.symm)]⟩
  obtain ⟨z,hz,he⟩ := mv_step (fun x _ => hd x) hab
  rw [uIcc_of_ge hab.le]
  exact ⟨z,Ioo_subset_Icc_self hz,by rw [← neg_sub (f a),← neg_sub a,neg_div_neg_eq,he,
    mul_div_cancel_left₀ _ (sub_ne_zero.mpr ha)]⟩

lemma derivative (hd : ∀ᶠ n in atTop, ∀ t, HasDerivAt (F n) (G n t) t)
    (hf : ∀ t, Tendsto (fun n => F n t) atTop (𝓝 (S t)))
    (hg : Tendsto (fun p : ℕ × ℝ => G p.1 p.2) (atTop ×ˢ 𝓝 y) (𝓝 a)) :
    HasDerivAt S a y := by
  apply hasDerivAt_iff_tendsto_slope.mpr
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨N,hN,D,hD,h⟩ := Filter.mem_prod_iff.mp (Metric.tendsto_nhds.mp hg _ (half_pos hε))
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp hD
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds y hr)]
    with z hz hz'
  have hn : z ≠ y := hz
  have hv := (convex_ball y r).ordConnected.uIcc_subset (Metric.mem_ball_self hr) hz'
  rw [slope_def_field]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  refine le_of_tendsto ((((hf z).sub (hf y)).div_const (z-y)).dist tendsto_const_nhds) ?_
  filter_upwards [hd,hN] with n he hi
  obtain ⟨t,ht,he'⟩ := mv_distance he hn.symm
  simp only [he']
  exact le_of_lt (h (a:=(n,t)) ⟨hi,hr' (hv ht)⟩)

end Tangential.SelectAverage
