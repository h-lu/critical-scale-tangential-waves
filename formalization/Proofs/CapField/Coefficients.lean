module
public import Proofs.CapField.Physical

/-! A uniform square-root rate for the metric perturbation and linear confinement of the upper state. -/
@[expose] public noncomputable section
namespace Tangential.CapField
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild Tangential.Geometry Wall Wall.Layer WaveTubeJets

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {p q : PhasePath.Point} {α β K D B C e R L ε I₁ : ℝ} {u v f w F G : Field}
    {X Y z : Pt} {i j k m : ℕ}

open CylPath

lemma deviations (d : Built g c A I₀) :
    ∃ D > 0, ∀ h, d.Valid h → ∀ x, |metric d h x - 1| ≤ D*√h ∧
      |dx (metric d h) x| ≤ D*√h ∧ |dy (metric d h) x| ≤ D*√h := by
  obtain ⟨C,hC,hc⟩ := two_bounds (SectionCut.curvature_reg d.geo)
  obtain ⟨K,hK,hk⟩ := two_bounds (pulse_reg d)
  refine ⟨C*K,by positivity,fun h hv x => ?_⟩
  have H {z y : ℝ} (hz : |z| ≤ C) (hy : |y| ≤ K) : |1 * √h * (z*y)| ≤ C*K*√h := by
    rw [one_mul,abs_mul,abs_mul z y,abs_of_nonneg (sqrt_nonneg _),mul_comm (√h)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hz hy (abs_nonneg _) hC.le) (sqrt_nonneg _)
  change |met d h 1 x.swap - 1| ≤ _ ∧ |dy (met d h 1) x.swap| ≤ _ ∧
    |dx (met d h 1) x.swap| ≤ _
  rw [met_eq d hv.1,add_sub_cancel_left,(derivatives d hv.1 1 x.swap).1,
    (derivatives d hv.1 1 x.swap).2]
  refine ⟨H (hc _).1 (hk _).1,H ?_ (hk _).1,H (hc _).1 ?_⟩
  · rw [abs_mul,abs_of_pos hv.1]
    exact (mul_le_of_le_one_right (abs_nonneg _) hv.2.1).trans (hc _).2
  rw [abs_mul,abs_of_nonneg (sqrt_nonneg h)]
  exact (mul_le_of_le_one_right (abs_nonneg _) (sqrt_le_one.mpr hv.2.1)).trans (hk _).2

lemma moderate (d : Built g c A I₀) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ x, metric d h x ∈ Icc (1/2:ℝ) 2 ∧
      |dx (metric d h) x| ≤ 1 ∧ |dy (metric d h) x| ≤ 1 := by
  filter_upwards [nice d,close d one_pos] with h hn hc x
  have h1 : (1:ℝ) ∈ Icc 0 1 := right_mem_Icc.mpr zero_le_one
  exact ⟨hn 1 h1 x.swap,(hc 1 h1 x.swap).2.2,(hc 1 h1 x.swap).2.1⟩

lemma growth (d : Built g c A I₀) :
    ∃ a D : ℝ, 0 < a ∧ 0 < D ∧ ∀ᶠ h in 𝓝[>] (0:ℝ),
      ∀ x, a * |x.2| - D ≤ state d h x ∧ |state d h x| ≤ D*(1+|x.2|) := by
  obtain ⟨y,hy⟩ := d.geo.k_min
  obtain ⟨z,hz⟩ := d.geo.k_max
  have ha := d.geo.pos y
  have hb := d.geo.pos z
  obtain ⟨K,hK,hk⟩ := front_bound d (half_pos ha)
  refine ⟨g.κ y/2,K+g.κ y+g.κ z,by positivity,by positivity,?_⟩
  filter_upwards [hk] with h he x
  have ht := he 1 (right_mem_Icc.mpr zero_le_one) (h*x.1) x.2
  rw [d.geo.path_one] at ht
  obtain ⟨hl,hr⟩ := abs_le.mp ht
  change _ ≤ front d h 1 (h*x.1) x.2 ∧ |front d h 1 (h*x.1) x.2| ≤ _
  have h₁ := mul_le_mul_of_nonneg_right (hy (h*x.1)) (abs_nonneg x.2)
  have h₂ := mul_le_mul_of_nonneg_right (hz (h*x.1)) (abs_nonneg x.2)
  have h₃ := mul_nonneg ha.le (abs_nonneg x.2)
  have h₄ := mul_nonneg hb.le (abs_nonneg x.2)
  have h₅ := mul_nonneg hK.le (abs_nonneg x.2)
  rw [abs_le]
  constructor
  · linarith only [h₁,hl,ha,hb]
  constructor
  · linarith only [h₁,hl,ha,hb,h₃,h₄,h₅]
  linarith only [h₂,hr,ha,hb,h₃,h₅]

lemma on_window (d : Built g c A I₀) :
    ∃ D > 0, ∀ᶠ h in 𝓝[>] (0:ℝ),
      ∀ x : Pt, |√h*x.2| ≤ 1 → |state d h x| ≤ D/h := by
  obtain ⟨a,C,ha,hC,hc⟩ := growth d
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [hc,d.valid] with h he hv x hx
  rw [abs_mul,abs_of_nonneg (sqrt_nonneg _)] at hx
  have hs := Real.sqrt_le_one.mpr hv.2.1
  have ht := (mul_le_of_le_one_right (sqrt_nonneg _) hx).trans hs
  rw [← mul_assoc,← sq,sq_sqrt hv.1.le] at ht
  apply (he x).2.trans
  rw [le_div_iff₀ hv.1]
  linarith only [mul_le_mul_of_nonneg_left (add_le_add hv.2.1 ht) hC.le]

end Tangential.CapField
