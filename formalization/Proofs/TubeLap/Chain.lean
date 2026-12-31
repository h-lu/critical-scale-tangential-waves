module
public import Proofs.ReflectLevel.Fixed

/-! Second derivatives along a smooth path and the frame identity for the Hessian. -/
@[expose] public noncomputable section
namespace Tangential.TubeLap
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure

variable {g : Geometry} {h y s : ℝ} {F f : Field} {p : Pt}

abbrev Hess (F : Field) (x : Pt) := fderiv ℝ (fderiv ℝ F) x

lemma along {w v : ℝ → Pt} (hf : ContDiff ℝ ∞ F) (hv : ∀ t, HasDerivAt w (v t) t) :
    deriv (F ∘ w) = fun t => fderiv ℝ F (w t) (v t) :=
  funext fun t => (((hf.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt t (hv t)).deriv

lemma twice {w v : ℝ → Pt} {a : Pt} (hf : ContDiff ℝ ∞ F)
    (hv : ∀ t, HasDerivAt w (v t) t) (ha : HasDerivAt v a y) :
    deriv (deriv (F ∘ w)) y = Hess F (w y) (v y) (v y) + fderiv ℝ F (w y) a := by
  rw [along hf hv]
  have hd := (hf.fderiv_right (m:=∞) (by simp)).differentiable (by simp)
  exact ((((hd _).hasFDerivAt).comp_hasDerivAt y (hv y)).clm_apply ha).deriv

lemma base_trace (hf : ContDiff ℝ ∞ F) (p : Pt) :
    lap F p = Hess F p (1,0) (1,0) + Hess F p (0,1) (0,1) := by
  have hx : ∀ t : ℝ, HasDerivAt (fun u : ℝ => (u,p.2)) (1,0) t :=
    fun t => (hasDerivAt_id' t).prodMk (hasDerivAt_const _ _)
  have hy : ∀ t : ℝ, HasDerivAt (fun u : ℝ => (p.1,u)) (0,1) t :=
    fun t => (hasDerivAt_const _ _).prodMk (hasDerivAt_id' t)
  have hex : dx (dx F) p = Hess F p (1,0) (1,0) := by
    exact (twice hf (v:=fun _ => (1,0)) hx (hasDerivAt_const p.1 _)).trans
      (by rw [map_zero,add_zero])
  have hey : dy (dy F) p = Hess F p (0,1) (0,1) := by
    exact (twice hf (v:=fun _ => (0,1)) hy (hasDerivAt_const p.2 _)).trans
      (by rw [map_zero,add_zero])
  exact congrArg₂ (· + ·) hex hey

lemma decompose (H : Pt →L[ℝ] Pt →L[ℝ] ℝ) (v : Pt) :
    H v v = H (1,0) (v.1 • v) + H (0,1) (v.2 • v) := by
  have hh : v.1 • ((1,0) : Pt) + v.2 • ((0,1) : Pt) = v := by ext <;> simp
  calc
    _ = H (v.1 • ((1,0) : Pt) + v.2 • ((0,1) : Pt)) v := by rw [hh]
    _ = _ := by rw [map_add,map_smul,map_smul,add_apply,
      smul_apply,smul_apply,map_smul,map_smul]

lemma frame_trace (hg : g.Admissible) (hf : ContDiff ℝ ∞ F) (y : ℝ) (x : Pt) :
    lap F x = Hess F x (deriv g.γ y) (deriv g.γ y) + Hess F x (g.normal y) (g.normal y) := by
  have h₁ := hg.frame.decomposition y (1,0)
  have h₂ := hg.frame.decomposition y (0,1)
  simp only [dot2,one_mul,zero_mul,zero_add,add_zero] at h₁ h₂
  rw [base_trace hf,decompose _ (deriv g.γ y),decompose _ (g.normal y),add_add_add_comm,
    ← map_add,← map_add,h₁,h₂]

end Tangential.TubeLap
