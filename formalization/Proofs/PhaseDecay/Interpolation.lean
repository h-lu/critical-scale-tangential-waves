module
public import Proofs.PhaseDecay.Bounds

/-! Directional interpolation on short intervals, with constants uniform over an open parameter set. -/
@[expose] public noncomputable section
namespace Tangential.PhaseDecay
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Galerkin PhaseGraph PhaseDisk
open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U : Set E} {f g : E → Line} {p : E} {a B M : ℝ}

lemma short {f g : Line} {δ w : ℝ} (hd : 0 < δ) (hw : 0 < w) (hw' : w ≤ 1)
    (hf : ∀ t ∈ Icc 0 δ, HasDerivAt f (g t) t)
    (hg : ∀ t ∈ Icc 0 δ, ∃ z : ℝ, HasDerivAt g z t ∧ |z| ≤ M)
    (hb : ∀ t ∈ Icc 0 δ, |f t| ≤ B * w^2) (hm : 0 ≤ M) :
    |g 0| ≤ (M*δ+2*B/δ) * w := by
  have ht := mul_pos hd hw
  have hsub : Icc 0 (δ*w) ⊆ Icc 0 δ :=
    Icc_subset_Icc le_rfl (mul_le_of_le_one_right hd.le hw')
  obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope f g ht
    (fun t h => (hf t (hsub h)).continuousAt.continuousWithinAt)
    (fun t h => hf t (hsub (Ioo_subset_Icc_self h)))
  have hse := hsub (Ioo_subset_Icc_self hs)
  have hm' : |g s - g 0| ≤ M*(δ*w) := by
    have hl := (convex_Icc (𝕜:=ℝ) 0 δ).norm_image_sub_le_of_norm_deriv_le
      (fun t h => (hg t h).choose_spec.1.differentiableAt) (C:=M)
      (fun t h => by rw [Real.norm_eq_abs,(hg t h).choose_spec.1.deriv]; exact (hg t h).choose_spec.2)
      (left_mem_Icc.mpr hd.le) hse
    rw [Real.norm_eq_abs,Real.norm_eq_abs,sub_zero,abs_of_pos hs.1] at hl
    exact hl.trans (mul_le_mul_of_nonneg_left hs.2.le hm)
  have h₀ := hb 0 (left_mem_Icc.mpr hd.le)
  have h₁ := hb (δ*w) (hsub (right_mem_Icc.mpr ht.le))
  have hn : |g s| ≤ 2*B/δ*w := by
    rw [he,sub_zero,abs_div,abs_of_pos ht,div_le_iff₀ ht]
    exact (abs_sub _ _).trans ((add_le_add h₁ h₀).trans_eq (by field_simp; ring))
  rw [add_mul,mul_assoc]
  exact (abs_sub_abs_le_abs_sub (g 0) (g s) |>.trans
    ((abs_sub_comm _ _).le.trans hm') |> sub_le_iff_le_add.mp).trans
      (add_le_add le_rfl hn)

/-- Locally uniform rapid normal decay. -/
def Fast (U : Set E) (f : E → Line) : Prop :=
  ∀ p ∈ U, ∀ a : ℝ, 0 < a → ∃ B : ℝ, 0 < B ∧
    ∀ᶠ y in 𝓝 p, ∀ s, |f y s| ≤ B * exp (-a*|s|)

def step (v : E) (f : E → Line) (p : E) (s : ℝ) :=
  fderiv ℝ (fun y => f y s) p v

lemma along (v : E) (h : ∀ᶠ y in 𝓝 p, y ∈ U) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ y in 𝓝 p, ∀ t ∈ Icc 0 δ, y + t • v ∈ U := by
  have ht : ContinuousAt (fun z : E × ℝ => z.1 + z.2 • v) (p,0) := by fun_prop
  have hh : ∀ᶠ z : E × ℝ in 𝓝 (p,0), z.1 + z.2 • v ∈ U :=
    ht.eventually (by simpa using h)
  rw [nhds_prod_eq] at hh
  obtain ⟨s,hs,t,ht,hst⟩ := mem_prod_iff.mp hh
  obtain ⟨δ,hδ,hdt⟩ := Metric.mem_nhds_iff.mp ht
  refine ⟨δ/2,by positivity,?_⟩
  filter_upwards [hs] with y hy r hr
  exact hst (a:=(y,r)) ⟨hy,hdt (Metric.mem_ball.mpr (by
    rw [Real.dist_eq,sub_zero,abs_of_nonneg hr.1]; linarith [hr.2]))⟩

end Tangential.PhaseDecay
