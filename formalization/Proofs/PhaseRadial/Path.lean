module
public import Proofs.PhaseScalar.Domain

/-! The Euler derivative on the action disk and the radial change in frequency. -/
@[expose] public noncomputable section
namespace Tangential.PhaseRadial
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Galerkin PhaseGraph PhaseDisk PhaseDecay PhasePath PhaseOrbit PhaseScalar
open scoped RealInnerProductSpace

variable {c : Cells} {F : ℝ → Field} {P : Line} {Z : Pt} {j α r d H₀ : ℝ}
  {x y z f : H c.LStar}
variable (b : Frame c c.LStar) (h : ActionData c F P)

def E (Z : Pt) := fderiv ℝ (disk b) Z Z
def delta (c : Cells) (Z : Pt) := 2*action Z * deriv c.k (action Z)
def L (Z : Pt) := op b (ratio c Z) (disk b Z)
def forcing (Z : Pt) := (2*speed c Z/c.kStar^2) • b.angularOp (disk b Z)
def Q (Z : Pt) (x : H c.LStar) := ⟪forcing b Z,b.R x⟫ / c.LStar
def inertia (c : Cells) (Z : Pt) := action Z / speed c Z
def dilation (Z : Pt) (t : ℝ) := t • Z

lemma initial (Z : Pt) : dilation Z 1 = Z := one_smul _ _

lemma action_dilation (Z : Pt) (t : ℝ) : action (dilation Z t) = t^2 * action Z := by
  simp only [dilation,action,dot2,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

lemma dilation_deriv (Z : Pt) : HasDerivAt (dilation Z) Z 1 := by
  simpa only [one_smul] using! (hasDerivAt_id' (1:ℝ)).smul_const Z

lemma action_deriv (Z : Pt) :
    HasDerivAt (fun t => action (dilation Z t)) (2*action Z) 1 := by
  simp only [action_dilation]
  simpa using ((hasDerivAt_id' (1:ℝ)).fun_pow 2).mul_const (action Z)

lemma inside (hz : action Z < c.jMax) : ∀ᶠ t in 𝓝 (1:ℝ), action (dilation Z t) < c.jMax :=
  (action_deriv Z).continuousAt.eventually (gt_mem_nhds (by simpa only [initial] using hz))

lemma E_zero : E b 0 = 0 := map_zero _

lemma delta_zero (c : Cells) : delta c 0 = 0 := by rw [delta,act_zero,mul_zero,zero_mul]

lemma forcing_zero : forcing b 0 = 0 := by rw [forcing,disk_zero,b.linePoint_K,smul_zero]

lemma delta_spin (c : Cells) (Z : Pt) (α : ℝ) : delta c (spin α Z) = delta c Z := by
  rw [delta,delta,spin_act]

include h

lemma k_pos (hz : action Z < c.jMax) : 0 < speed c Z := by
  rcases (act Z).eq_or_lt with he|hp
  · rw [speed,← he,h.localLaw.value]
    exact h.lines.kStar_pos
  exact h.k_pos ⟨hp,hz⟩

lemma delta_ne (hz : action Z < c.jMax) (hp : 0 < action Z) : delta c Z ≠ 0 :=
  mul_ne_zero (mul_pos two_pos hp).ne' (h.k_slope ⟨hp.le,hz⟩).ne

lemma delta_smooth (hz : action Z < c.jMax) : ContDiffAt ℝ ∞ (delta c) Z :=
  (contDiffAt_const.mul (act_analytic _).contDiffAt).mul
    ((h.k_analytic _ ⟨act _,hz⟩).deriv.contDiffAt.comp Z (act_analytic _).contDiffAt)

lemma E_smooth (hz : action Z < c.jMax) : ContDiffAt ℝ ∞ (E b) Z :=
  ((disk_analytic b h hz).contDiffAt (n:=∞)).fderiv_right (by simp) |>.clm_apply contDiffAt_id

lemma disk_deriv (hz : action Z < c.jMax) :
    HasDerivAt (fun t => disk b (dilation Z t)) (E b Z) 1 := by
  have hv := (disk_analytic b h (show action (dilation Z 1) < c.jMax by rwa [initial])).differentiableAt.hasFDerivAt.comp_hasDerivAt 1 (dilation_deriv Z)
  rw [initial] at hv
  exact hv

lemma speed_deriv (hz : action Z < c.jMax) :
    HasDerivAt (fun t => speed c (dilation Z t)) (delta c Z) 1 := by
  have hx := (h.k_analytic _ (show action (dilation Z 1) ∈ Ico 0 c.jMax by
    rw [initial]; exact ⟨act _,hz⟩)).differentiableAt.hasDerivAt.comp 1 (action_deriv Z)
  rw [initial,mul_comm] at hx
  exact hx

end Tangential.PhaseRadial
