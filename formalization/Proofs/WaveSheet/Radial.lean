module
public import Proofs.WaveSheet.Pull

/-! The gain of the small oscillation radius for every mixed derivative, by integration along a radius. -/
@[expose] public noncomputable section
namespace Tangential.WaveSheet
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild CylPath WaveTrial WaveParam PhaseBound PhaseWindow

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {u v f : Field} {F G : ℝ → Profile} {φ : Profile} {i j k : ℕ}
  {C B K e R : ℝ}

lemma norm_axis (I α : ℝ) : ‖axis (polar I α)‖ ≤ √(2*I) := by
  have he : ‖axis (polar I α)‖ = ‖polar I α‖ := by
    simp only [axis,Prod.norm_def,_root_.norm_zero,
      max_eq_right (le_max_of_le_left (norm_nonneg _))]
  rw [he,polar,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _)]
  apply mul_le_of_le_one_right (sqrt_nonneg _)
  simp only [Prod.norm_def,max_le_iff,Real.norm_eq_abs]
  exact ⟨abs_cos_le_one _,abs_sin_le_one _⟩

lemma segment (hZ : action Z ≤ I₀) (ht : t ∈ Icc (0:ℝ) 1) :
    action (t • Z) ≤ I₀ := by
  have he : action (t • Z) = t^2 * action Z := by simp [action,dot2]; ring
  rw [he]
  exact (mul_le_of_le_one_left (PhaseDisk.act Z) (pow_le_one₀ ht.1 ht.2)).trans hZ

lemma radial (hi : I ∈ Icc 0 I₀) (hf : ∀ w ∈ wRange I₀, ContDiffAt ℝ ∞ φ w)
    (hb : ∀ w ∈ wRange I₀, ‖fderiv ℝ φ w‖ ≤ B) (hB : 0 ≤ B) (y s α : ℝ) :
    |φ (1,y,s,polar I α) - φ (1,y,s,0)| ≤ B * √(2*I) := by
  let q := fun t : ℝ => ((1,y,s,t • polar I α) : WPoint)
  have hm (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : q t ∈ wRange I₀ :=
    ⟨⟨zero_le_one,le_rfl⟩,segment ((PhaseDisk.act_eq hi.1 α).trans_le hi.2) ht⟩
  have hd (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt (φ ∘ q) (fderiv ℝ φ (q t) (axis (polar I α))) t := by
    have hq : HasDerivAt q (axis (polar I α)) t :=
      (hasDerivAt_const t _).prodMk ((hasDerivAt_const t _).prodMk
        ((hasDerivAt_const t _).prodMk (by simpa using (hasDerivAt_id' t).smul_const (polar I α))))
    exact ((hf _ (hm t ht)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt _ hq
  have he := (convex_Icc (𝕜:=ℝ) (0:ℝ) 1).norm_image_sub_le_of_norm_deriv_le
    (fun t ht => (hd t ht).differentiableAt) (C:=B*√(2*I))
    (fun t ht => by
      rw [(hd t ht).deriv]
      exact ((fderiv ℝ φ (q t)).le_opNorm _).trans
        (mul_le_mul (hb _ (hm t ht)) (norm_axis I α) (norm_nonneg _) hB))
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  simpa [q,Real.norm_eq_abs] using he

lemma path_zero (z : Path d h 1 I) : Path d h 1 0 :=
  ⟨z.valid,z.slope,le_rfl,d.range.1.le⟩

lemma centered (d : Built g c A I₀) (hf : Rapid (PhaseWindow.window I₀) k F) (i j : ℕ) :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ I, Path d h 1 I → ∀ δ x,
      |mixed (read d h I δ (F h)) i j x - mixed (read d h 0 0 (F h)) i j x| ≤
        C*h^k*√(2*I) := by
  have hr := rapid d hf i j
  obtain ⟨C,hC,hb⟩ := hr.estimate 1 0
  refine ⟨C,hC,?_⟩
  filter_upwards [evaluate d hf i j,hb,hr.reg] with h he hv hu I z δ x
  rw [he I z δ,he 0 (path_zero z) 0]
  have hh := z.pos
  have ht := radial z.act (φ:=jets d F i j h) hu (B:=C*h^k)
    (fun w hw => by simpa only [zero_mul,exp_zero,one_mul,norm_iteratedFDeriv_one] using hv w hw)
    (by positivity) (h*x.1) x.2 (phase d h 1 I δ x.1)
  simpa [read,point,Approximation.longPoint,phase,polar] using ht

end Tangential.WaveSheet
