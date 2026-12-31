module
public import Proofs.PhaseDecay.Equation

/-! Smooth, rapidly decreasing normal profiles on the entire open action disk. -/
@[expose] public noncomputable section
namespace Tangential.PhaseDecay
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Galerkin PhaseGraph PhaseDisk
open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U : Set E} {f g : E → Line} {p : E} {a B M : ℝ}

variable {c : Cells} {F : ℝ → Field} {P : Line} {Z : Pt} {j s α : ℝ}
variable (b : Frame c c.LStar) (h : ActionData c F P)

def revolution (Z : Pt) (t : ℝ) := spin t Z

lemma rotation_deriv (Z : Pt) (t : ℝ) :
    HasDerivAt (revolution Z) (rot (revolution Z t)) t := by
  have hx := ((hasDerivAt_cos t).mul_const Z.1).sub ((hasDerivAt_sin t).mul_const Z.2)
  have hy := ((hasDerivAt_sin t).mul_const Z.1).add ((hasDerivAt_cos t).mul_const Z.2)
  convert hx.prodMk hy using 1 <;> try rfl
  simp only [rot,revolution,spin]
  congr 1 <;> ring

lemma rotation (c : Cells) : Flow (domain c) rot revolution := by
  refine ⟨fun _ _ => by unfold rot; fun_prop,fun p hp t => ?_,
    fun p _ => by simp [revolution,spin],fun p _ => rotation_deriv p⟩
  change action (spin t p) < c.jMax
  rwa [spin_act]

section
omit [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma view_angle (X : E → H c.LStar) (p : E) (s : ℝ) :
    view b X p s = b.angles (X p) (s,0) := by
  rw [b.angles_eq,stretch_apply,mul_zero]; rfl

lemma orbit_physical {γ : E → ℝ → E} {X : E → H c.LStar}
    (he : ∀ t, X (γ p t) = turn b t (X p)) (k : E → ℝ) :
    orbit γ k (view b X) p = stretch (k p/c.kStar) (b.B (X p)) := by
  rw [← b.angles_physical]
  funext z
  rw [orbit,view_angle,he,translate,shift,zero_add]
  rfl

end

def profile (Z : Pt) := view b (disk b) Z
def speed (c : Cells) (Z : Pt) := c.k (action Z)

include h

lemma speed_smooth (hz : Z ∈ domain c) : ContDiffAt ℝ ∞ (speed c) Z :=
  ((h.k_analytic _ ⟨act _,hz⟩).comp (act_analytic Z)).contDiffAt

lemma disk_eq (hz : Z ∈ domain c) :
    DeficitPDE c.upper (orbit revolution (speed c) (profile b) Z) := by
  unfold profile
  rw [orbit_physical b (X:=disk b) (γ:=revolution) (equivariant b h hz)]
  have hr := speed_pos h hz
  exact b.physical_equation hr (mul_div_cancel₀ c.LStar hr.ne') (solves b h hz)

theorem disk_family : Family (domain c) (profile b) :=
  (rotation c).wave (fun _ hz => speed_smooth h hz) h.lines.isUpper
    (disk_param b h) (fun _ hz => disk_eq b h hz)

theorem profile_polar (hj : j ∈ Ico 0 c.jMax) (s α : ℝ) :
    profile b (polar j α) s = c.F j (s,α) := by
  rw [profile,view_angle,PhaseDisk.read b h hj,shift,zero_add]

end Tangential.PhaseDecay
