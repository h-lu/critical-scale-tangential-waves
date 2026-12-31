module
public import Proofs.ModeIntegral.Density

/-! The translated physical first jet as a background field for moving normal tests. -/
@[expose] public noncomputable section
namespace Tangential.ModeIntegral
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure ModeBounds ModeChart ModeWindow ModeCompact ModeScale
open Wall.Blowup Deformation

variable {g : Geometry} {h a ρ t s y S η : ℝ} {p x : Pt} {f r R V : Field}
  {H Y Z T : Steps} {U W F G : Solutions} {X : ℕ → Pt} {cell : Cells}
variable {u v : Field} {B M D L : ℝ} {b : ModePeak.Bounds L}

variable (P : Wall.Layer.Patch g) {N : Solutions}

def waves (P : Wall.Layer.Patch g) (ρ : ℝ) (H Y Z : Steps) (U : Solutions) : Solutions :=
  fun n => wave P ρ (H n) (Y n) (Z n) (U n)

lemma dilate_first (h : First F f) (hs : ∀ n, Differentiable ℝ (F n)) (ρ : ℝ) :
    First (fun n => dilate (F n) ρ⁻¹) (dilate f ρ⁻¹) := by
  have hd := h.regular.differentiable (by simp)
  refine ⟨smooth_dilate h.regular _,fun x X hx =>
    h.value _ _ (contract_limit ρ hx),fun x X hx => ?_,fun x X hx => ?_⟩
  · simp only [dx_dilate (hs _),dx_dilate hd,Pi.smul_apply,smul_eq_mul]
    exact (h.normal _ _ (contract_limit ρ hx)).const_mul _
  simp only [dy_dilate (hs _),dy_dilate hd,Pi.smul_apply,smul_eq_mul]
  exact (h.tangent _ _ (contract_limit ρ hx)).const_mul _

lemma guard (hH : Tendsto H atTop (𝓝[>] 0)) (hρ : 0 < ρ)
    (v : ∀ n, Sample g (H n) (W n) (U n) b (Y n) (Z n)) (A : ℝ) :
    ∃ M > 0, ∀ᶠ n in atTop, ∀ p : Pt, ρ⁻¹*p.1 ∈ ReflectLift.band (H n) → |p.2| ≤ A →
      Guard (waves P ρ H Y Z U n) p (M*exp (-(b.a/2*ρ⁻¹)*|p.1|)) := by
  obtain ⟨M,hM,he⟩ := ModeWindow.tail P hH v (ρ⁻¹*A)
  have ht : Tendsto (fun n => 2*√(H n)) atTop (𝓝 0) := by
    simpa using (hH.mono_right nhdsWithin_le_nhds).sqrt.const_mul 2
  refine ⟨(1+ρ⁻¹)*M,by positivity,?_⟩
  filter_upwards [he,ht.eventually (ge_mem_nhds (show 0 < g.r₀/4 by
    linarith [P.geo.tubular.1]))] with n hn hk p hp hy
  have hh := (v n).reg.step.pos
  have hd := (v n).window_smooth P
  have hw : |H n*(contract ρ p).1| ≤ g.r₀/4 := (ReflectLift.band_bound hh hp).trans hk
  have hl : |(contract ρ p).2| ≤ ρ⁻¹*A := by
    rw [contract,abs_mul,abs_of_pos (inv_pos.mpr hρ)]
    exact mul_le_mul_of_nonneg_left hy (by positivity)
  obtain ⟨h₀,h₁,h₂⟩ := hn (contract ρ p) hw hl
  have hr : -(b.a/2*ρ⁻¹)*|p.1| = -(b.a/2)*|(contract ρ p).1| := by
    rw [contract,abs_mul,abs_of_pos (inv_pos.mpr hρ)]
    ring
  have hf := hd.differentiable (by simp)
  rw [hr,Guard,waves,wave,dx_dilate hf,dy_dilate hf,Pi.smul_apply,Pi.smul_apply,
    smul_eq_mul,smul_eq_mul,abs_mul,abs_mul ρ⁻¹,abs_of_pos (inv_pos.mpr hρ),mul_assoc]
  have hpos := mul_pos hM (exp_pos (-(b.a/2)*|(contract ρ p).1|))
  refine ⟨h₀.trans (le_mul_of_one_le_left hpos.le (le_add_of_nonneg_right (by positivity))),?_,?_⟩
  · exact (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ ρ⁻¹)).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hpos.le)
  exact (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ ρ⁻¹)).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hpos.le)

end Tangential.ModeIntegral
