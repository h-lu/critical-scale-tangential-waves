module
public import Proofs.Long.Equation

/-! Compactness using gradient control on each fixed square once the
two ends of a growing strip are far enough away. -/
public noncomputable section
namespace Tangential
open Set Filter TopologicalSpace
open scoped Topology
variable {c : Cells} {D W Y : ℕ → Field} {T : ℕ → ℝ}

lemma line_dist_unit {f g : Line} {s t B : ℝ}
    (hd : ∀ x, HasDerivAt f (g x) x) (hb : ∀ x, |x-s| ≤ 1 → |g x| ≤ B)
    (ht : |s-t| ≤ 1) : |f s-f t| ≤ B*|s-t| := by
  have hh := abs_le.mp ht
  have h := (convex_Icc (𝕜:=ℝ) (s-1) (s+1)).norm_image_sub_le_of_norm_deriv_le
    (fun x _ => (hd x).differentiableAt) (C:=B) (fun x hx => by
      rw [(hd x).deriv,Real.norm_eq_abs]
      exact hb x (abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩))
    (x:=t) (y:=s) ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩
  simpa only [Real.norm_eq_abs] using h

lemma square_lip {f : Field} {x y : Pt} {B : ℝ} (hd : Differentiable ℝ f) (hB : 0 ≤ B)
    (hg : ∀ p ∈ square x 1, |dx f p| ≤ B ∧ |dy f p| ≤ B) (hy : dist x y < 1) :
    dist (f x) (f y) ≤ (B+B)*dist x y := by
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq] at hy
  have h1 := line_dist_unit (s:=x.1) (t:=y.1) (f:=fun s => f (s,x.2))
    (g:=fun s => dx f (s,x.2)) (fun s => slice_x hd (s,x.2))
    (fun s hs => (hg (s,x.2) ⟨hs,by simp⟩).1) (le_max_left .. |>.trans hy.le)
  have h2 := line_dist_unit (s:=x.2) (t:=y.2) (f:=fun z => f (y.1,z))
    (g:=fun z => dy f (y.1,z)) (fun z => slice_y hd (y.1,z))
    (fun z hz => (hg (y.1,z) ⟨by
      change |y.1-x.1| ≤ 1
      rw [abs_sub_comm]
      exact (le_max_left ..).trans hy.le,hz⟩).2) ((le_max_right ..).trans hy.le)
  rw [Real.dist_eq,add_mul,Prod.dist_eq,Real.dist_eq,Real.dist_eq]
  exact (abs_sub_le _ (f (y.1,x.2)) _).trans (add_le_add
    (h1.trans (mul_le_mul_of_nonneg_left (le_max_left ..) hB))
    (h2.trans (mul_le_mul_of_nonneg_left (le_max_right ..) hB)))

lemma growing_extract (hb : ∀ p, ∀ᶠ n in atTop, |D n p| ≤ 1)
    (hd : ∀ x, ∃ L : ℝ, 0 < L ∧ ∀ᶠ n in atTop, ∀ y, dist x y < 1 →
      dist (D n x) (D n y) ≤ L*dist x y) :
    ∃ (φ : ℕ → ℕ) (f : Field), StrictMono φ ∧ Continuous f ∧
      ∀ x, ∀ a : ℕ → Pt, Tendsto a atTop (𝓝 x) →
        Tendsto (fun n => D (φ n) (a n)) atTop (𝓝 (f x)) := by
  let d := denseSeq Pt
  let S := {a : ℕ → ℝ | ∀ i, a i ∈ Icc (-1) 1}
  have hc : IsCompact S := isCompact_pi_infinite fun _ => isCompact_Icc
  obtain ⟨g,_,φ,hφ,hg⟩ := hc.tendsto_subseq
    (x:=fun n i => max (-1) (min 1 (D n (d i)))) (fun n i =>
      ⟨le_max_left ..,max_le (by norm_num) (min_le_left ..)⟩)
  have hg' (i) : Tendsto (fun n => D (φ n) (d i)) atTop (𝓝 (g i)) := by
    apply (tendsto_pi_nhds.mp hg i).congr'
    filter_upwards [hφ.tendsto_atTop.eventually (hb (d i))] with n hn
    exact (congrArg (max (-1)) (min_eq_right (abs_le.mp hn).2)).trans
      (max_eq_right (abs_le.mp hn).1)
  have ht (x) : CauchySeq (fun n => D (φ n) x) := by
    obtain ⟨L,hL,h⟩ := hd x
    obtain ⟨M,hM⟩ := eventually_atTop.mp (hφ.tendsto_atTop.eventually h)
    apply Metric.cauchySeq_iff.mpr
    intro ε he
    obtain ⟨i,hi⟩ := (denseRange_denseSeq Pt).exists_dist_lt x
      (show 0 < min 1 (ε/3/L) by positivity)
    have hi' : dist x (d i) < 1 := (lt_min_iff.mp hi).1
    have h0 : L*dist x (d i) < ε/3 := by
      rw [mul_comm]
      exact (lt_div_iff₀ hL).mp (lt_min_iff.mp hi).2
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp (hg' i).cauchySeq (ε/3) (by positivity)
    refine ⟨max M N,fun m hm n hn => ?_⟩
    have h1 := (hM m ((le_max_left ..).trans hm) _ hi').trans_lt h0
    have h2 := (hM n ((le_max_left ..).trans hn) _ hi').trans_lt h0
    rw [dist_comm] at h2
    have hh := hN m ((le_max_right ..).trans hm) n ((le_max_right ..).trans hn)
    exact (dist_triangle4 _ (D (φ m) (d i)) (D (φ n) (d i)) _).trans_lt (by linarith)
  choose f hf using fun x => cauchySeq_tendsto_of_complete (ht x)
  refine ⟨φ,f,hφ,continuous_iff_continuousAt.mpr (fun x => ?_),fun x a ha => ?_⟩
  · obtain ⟨L,hL,h⟩ := hd x
    refine Metric.continuousAt_iff.mpr fun ε he => ⟨min 1 (ε/L),by positivity,fun y hy => ?_⟩
    rw [dist_comm] at hy ⊢
    refine lt_of_le_of_lt (le_of_tendsto ((hf x).dist (hf y))
      ((hφ.tendsto_atTop.eventually h).mono fun n hn => hn y (lt_min_iff.mp hy).1)) ?_
    rw [mul_comm]
    exact (lt_div_iff₀ hL).mp (lt_min_iff.mp hy).2
  obtain ⟨L,_,h⟩ := hd x
  have he : Tendsto (fun n => dist x (a n)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x:=x)).dist ha
  refine (hf x).congr_dist (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (show Tendsto (fun n => L*dist x (a n)) atTop (𝓝 0) by simpa using he.const_mul L)
    (Eventually.of_forall fun _ => dist_nonneg) ?_)
  filter_upwards [hφ.tendsto_atTop.eventually h,he.eventually (gt_mem_nhds one_pos)] with n hn hx
  exact hn (a n) hx

lemma ChordField.extract (hc : c.Lines) (hq : c.PulseStatement) (ht : Tendsto T atTop atTop)
    (hd : ∀ n, ChordField c (T n) (W n) (Y n) (D n))
    (hu : ∀ n, Uniform (window (T n)) (D n) 1) :
    ∃ (φ : ℕ → ℕ) (f : Field), StrictMono φ ∧ Continuous f ∧
      ∀ x, ∀ a : ℕ → Pt, Tendsto a atTop (𝓝 x) →
        Tendsto (fun n => D (φ n) (a n)) atTop (𝓝 (f x)) := by
  apply growing_extract
  · intro p
    filter_upwards [ht.eventually (eventually_ge_atTop (2*|p.2|))] with n hn
    exact hu _ _ (show |p.2| ≤ T n / 2 by linarith)
  intro p
  obtain ⟨B,hB,hb⟩ := ChordField.local_gradient hc hq p
  refine ⟨B+B,by positivity,?_⟩
  filter_upwards [ht.eventually (eventually_ge_atTop (2*(|p.2|+2)))] with n hn
  exact fun _ => square_lip ((hd n).reg.differentiable (by decide)) hB.le
    (hb (hd n) (hu n) (by linarith))

end Tangential
