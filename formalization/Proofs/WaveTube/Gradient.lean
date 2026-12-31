module
public import Proofs.WaveTube.Compare

/-! The physical Dirichlet density in normal and stretched tangent coordinates. -/
@[expose] public noncomputable section
namespace Tangential.WaveTube
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild CylPath CylStrip TubeMeasure

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {M V f u v w F G : Field} {C B D T L R e ε l μ γ : ℝ} {p : Pt} {i j : ℕ}


def read (g : Geometry) (h : ℝ) (f : Field) := f ∘ place g h

lemma frame_square (hg : g.Admissible) (y : ℝ) (v : Pt) :
    dot2 v (g.normal y)^2 + dot2 v (deriv g.γ y)^2 = v.1^2 + v.2^2 := by
  have he := congrArg (dot2 v) (hg.frame.decomposition y v)
  simp only [dot2,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at he ⊢
  linear_combination he

lemma normal (hg : g.Admissible) (hf : DifferentiableAt ℝ f (place g h x)) :
    dx (read g h f) x = h * dot2 (grad f (place g h x)) (g.normal (h*x.2)) := by
  have he := hf.hasFDerivAt.comp_hasDerivAt (f:=fun t => chart g h (h*x.2,t)) x.1 (TubeLap.normal_deriv hg h (h*x.2) x.1)
  rw [map_smul,smul_eq_mul,Wall.gradient_apply hf] at he
  exact he.deriv

lemma tangent (hg : g.Admissible) (hf : DifferentiableAt ℝ f (place g h x)) :
    dy (read g h f) x = h * (jac g h x * dot2 (grad f (place g h x)) (deriv g.γ (h*x.2))) := by
  have hi := (TubeLap.tangent_deriv hg h (h*x.2) x.1).scomp x.2 ((hasDerivAt_id' x.2).const_mul h)
  have he := hf.hasFDerivAt.comp_hasDerivAt (f:=fun t => chart g h (h*t,x.1)) x.2 hi
  rw [mul_one,TubeLap.tangent,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
    Wall.gradient_apply hf] at he
  exact he.deriv

lemma gradient (hg : g.Admissible) (hx : x ∈ strip g h)
    (hf : DifferentiableAt ℝ f (place g h x)) :
    dx (read g h f) x ^ 2 + dy (read g h f) x ^ 2 / jac g h x ^ 2 =
      h^2 * (dx f (place g h x) ^ 2 + dy f (place g h x) ^ 2) := by
  have hp := jac_pos hg hx
  rw [normal hg hf,tangent hg hf]
  have he := frame_square hg (h*x.2) (grad f (place g h x))
  change _ = h^2*((grad f (place g h x)).1^2 + (grad f (place g h x)).2^2)
  rw [← he]
  field_simp

lemma read_reg (hg : g.Admissible) (hx : x ∈ strip g h) (hf : ContDiffOn ℝ ∞ f g.Ω) :
    ContDiffAt ℝ ∞ (read g h f) x :=
  (hf.contDiffAt (hg.isOpen.mem_nhds (inside hg hx))).comp x (place_smooth hg h).contDiffAt

lemma zero_jet (hz : f =ᶠ[𝓝 x] fun _ => 0) : f x = 0 ∧ dx f x = 0 ∧ dy f x = 0 := by
  refine ⟨hz.eq_of_nhds,?_,?_⟩
  · rw [(TubeLap.dx_congr hz).eq_of_nhds]
    simp [dx]
  rw [(TubeLap.dy_congr hz).eq_of_nhds]
  simp [dy]

end Tangential.WaveTube
