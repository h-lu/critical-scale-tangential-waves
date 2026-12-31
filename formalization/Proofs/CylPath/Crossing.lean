module
public import Proofs.CylPath.Inverse
public import Proofs.Arc.Transverse

/-! Uniform linearization of the physical crossing throughout the moving outer strip. -/
@[expose] public noncomputable section
namespace Tangential.CylPath
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild Arc

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

lemma crossing_near (hg : g.Admissible) (ha : 0 < a) :
    ∃ R > 0, ∀ y r, |r| < R → g.tube y r ∈ g.Ω ∧
      |g.q (g.tube y r) - g.κ y*r| ≤ a*|r| := by
  let P := fun t r => g.tube t r ∈ g.Ω ∧ |normalSlope g (t,r) - g.κ t| < a
  have he (y) (_ : y ∈ Icc 0 g.ell) : ∀ᶠ z : Pt in 𝓝 (y,0), P z.1 z.2 := by
    have hc := ((hg.frame.slope_cont y).sub
      (hg.kappa.continuous.comp continuous_fst).continuousAt).abs
    have hs : |normalSlope g (y,0) - g.κ y| < a := by
      rw [normalSlope,tube_zero,hg.frame.normal_deriv,sub_self,abs_zero]
      exact ha
    have hm : g.tube y 0 ∈ g.Ω := by rw [tube_zero]; exact hg.mem y
    filter_upwards [(hg.frame.tube_smooth.continuous.continuousAt (x:=(y,0)))
      (hg.isOpen.mem_nhds hm),hc (gt_mem_nhds hs)] with z hz hu
    exact ⟨hz,hu⟩
  obtain ⟨R,hR,hr⟩ := Arc.strip isCompact_Icc P he
  have hh (y r) (h : |r| < R) : P y r := by
    obtain ⟨z,hz,hy⟩ := hg.frame.reduce y
    simpa only [P,normalSlope,Geometry.tube,Geometry.normal,Geometry.κ,hy] using
      hr z hz r (by rwa [Real.norm_eq_abs])
  refine ⟨R,hR,fun y r h => ⟨(hh _ _ h).1,?_⟩⟩
  let f := fun s => g.q (g.tube y s) - g.κ y*s
  have hd (s) (hs : s ∈ Ioo (-R) R) :
      HasDerivAt f (normalSlope g (y,s) - g.κ y) s := by
    simpa only [mul_one] using! (normal_slope hg.frame (hh y s (abs_lt.mpr hs)).1).sub
      ((hasDerivAt_id' s).const_mul (g.κ y))
  have hm := (convex_Ioo (𝕜:=ℝ) (-R) R).norm_image_sub_le_of_norm_deriv_le
    (f:=f) (fun s hs => (hd _ hs).differentiableAt) (C:=a) (fun s hs => by
      rw [(hd _ hs).deriv,Real.norm_eq_abs]
      exact (hh y s (abs_lt.mpr hs)).2.le) (x:=r) (y:=0) (abs_lt.mp h) ⟨neg_lt_zero.mpr hR,hR⟩
  simpa only [f,tube_zero,hg.vanishes,mul_zero,sub_zero,Real.norm_eq_abs,abs_neg,
    zero_sub] using hm

lemma strip_limit (hr : 0 < r) : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s,
    |√h*s| ≤ 2 → |h*s| < r := by
  have hl : Tendsto (fun h : ℝ => √h*2) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((continuous_sqrt.tendsto 0).mul_const 2).mono_left
      (nhdsWithin_le_nhds (s:=Ioi 0))
  filter_upwards [hl.eventually (gt_mem_nhds hr),self_mem_nhdsWithin] with h hb hh s hs
  have hh : 0 < h := hh
  rw [abs_mul,abs_of_pos hh]
  rw [abs_mul,abs_of_nonneg (sqrt_nonneg _)] at hs
  have hu := mul_le_mul_of_nonneg_left hs (sqrt_nonneg h)
  rw [← mul_assoc,mul_self_sqrt hh.le] at hu
  exact hu.trans_lt hb

lemma physical_bound (d : Built g c A I₀) (ha : 0 < a) :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ y s, |√h*s| ≤ 2 →
      |g.Bh A h (g.tube y (h*s)) - g.κ y * (|s|)| ≤ C + a * |s| := by
  obtain ⟨_,C,_,hC,he⟩ := d.upper.1
  obtain ⟨R,hR,hb⟩ := crossing_near d.geo ha
  refine ⟨C,hC,?_⟩
  filter_upwards [Wall.small_iff.mp he,strip_limit hR,self_mem_nhdsWithin] with h ht hv hh y s hs
  have hh : 0 < h := hh
  obtain ⟨hm,hu⟩ := hb y _ (hv s hs)
  have hc := ht.2.2.2.1 _ (subset_closure hm)
  simp only [Pi.sub_apply,Geometry.m] at hc
  have hw := (abs_abs_sub_abs_le_abs_sub _ _).trans hu
  rw [abs_mul,abs_of_pos (d.geo.pos y),abs_mul,abs_of_pos hh] at hw
  rw [Geometry.Bh,div_sub' hh.ne',abs_div,abs_of_pos hh,div_le_iff₀ hh]
  rw [abs_le] at hc hw ⊢
  constructor <;> linarith only [hc.1,hc.2,hw.1,hw.2]

end Tangential.CylPath
