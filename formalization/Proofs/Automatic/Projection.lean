module
public import Proofs.Automatic.Slope

@[expose] public noncomputable section
namespace Tangential.Wall.Automatic
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {g : Geometry} {A : ℝ → Field} {a C : ℝ} {f : Field}
namespace OuterScale
variable (s : OuterScale g A a C)

def Q (n : ℕ) := (s.σ/s.D n) • (s.d.q ∘ s.point n)
def tangent (z : Pt) := fderiv ℝ s.frame z (1,0)

lemma tangent_cont : Continuous s.tangent :=
  (s.frame_reg.continuous_fderiv (by simp)).clm_apply continuous_const

lemma tangent_proj (z : Pt) :
    s.σ * fderiv ℝ s.d.q (g.γ s.y) (s.tangent z) = dx level z := by
  let L := fderiv ℝ s.d.q (g.γ s.y)
  have he : level = fun x => 1 + (s.σ • (L ∘ s.frame)) x :=
    funext fun x => congrArg (1+·) (s.projection x).symm
  have hf := s.frame_reg.differentiable (by simp)
  have hd := (L.differentiable.comp hf)
  rw [dx_eq (level_reg.differentiable (by simp) _),he,fderiv_const_add,
    fderiv_const_smul (hd _),fderiv_comp _ (L.differentiable _) (hf _),L.fderiv]
  rfl

lemma point_x (hf : ContDiff ℝ ∞ f) (n) (z) :
    dx (f ∘ s.point n) z =
      s.D n * fderiv ℝ f (s.point n z) (s.tangent z) := by
  have ht : fderiv ℝ (s.point n) z = s.D n • fderiv ℝ s.frame z :=
    (((s.frame_reg.differentiable (by simp) z).hasFDerivAt.const_smul (s.D n)).const_add
      (s.X n)).fderiv
  rw [dx_eq ((hf.comp (s.point_reg n)).differentiable (by simp) z),
    fderiv_comp _ (hf.differentiable (by simp) _) ((s.point_reg n).differentiable (by simp) _),
    ht,ContinuousLinearMap.comp_apply,smul_apply,map_smul,smul_eq_mul]
  rfl

lemma Q_x (n z) : dx (s.Q n) z =
    s.σ * fderiv ℝ s.d.q (s.point n z) (s.tangent z) := by
  rw [Q,dx_smul,Pi.smul_apply,smul_eq_mul,s.point_x s.d.q_reg,← mul_assoc,
    div_mul_cancel₀ _ (s.dp n).ne']

variable {τ : ℕ → ℕ} {Z : ℕ → Pt} {z : Pt}

lemma points (ht : Tendsto τ atTop atTop) (hz : Tendsto Z atTop (𝓝 z)) :
    Tendsto (fun n => s.point (τ n) (Z n)) atTop (𝓝 (g.γ s.y)) := by
  simpa using! (s.center.comp ht).add
    ((s.small.comp ht).smul (s.frame_reg.continuous.continuousAt.tendsto.comp hz))

lemma slope_limit (hf : ContDiff ℝ ∞ f) (ht : Tendsto τ atTop atTop) (hz : Tendsto Z atTop (𝓝 z)) :
    Tendsto (fun n => fderiv ℝ f (s.point (τ n) (Z n)) (s.tangent (Z n))) atTop
      (𝓝 (fderiv ℝ f (g.γ s.y) (s.tangent z))) := by
  have hc : Continuous (fun p : Pt × Pt => fderiv ℝ f p.1 (s.tangent p.2)) :=
    ((hf.continuous_fderiv (by simp)).comp continuous_fst).clm_apply
      (s.tangent_cont.comp continuous_snd)
  exact hc.continuousAt.tendsto.comp ((s.points ht hz).prodMk_nhds hz)

lemma Q_der : Tracks (fun n => dx (s.Q n)) (dx level) := by
  intro τ ht z Z hz
  simp only [s.Q_x,← s.tangent_proj]
  exact (s.slope_limit s.d.q_reg ht hz).const_mul _

end OuterScale

end Tangential.Wall.Automatic
