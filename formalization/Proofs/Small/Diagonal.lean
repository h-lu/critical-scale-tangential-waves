module
public import Proofs.Small.Parity

/-! Diagonalization of the linear part in graph coordinates.
All modes use the same period, independently of the detuning. -/
@[expose] public noncomputable section
namespace Tangential.Small
open Galerkin Spectral PeriodLaw MeasureTheory
open scoped RealInnerProductSpace
variable {c : Cells} {f : Line} {μ : ℝ}
  {b : Frame c tau} {x y z m : Space}

def mainOp (b : Frame c tau) (a : ℝ) : Space →L[ℝ] Space :=
  ContinuousLinearMap.id ℝ _ + (a-1) • b.angularOp

def P (b : Frame c tau) (a : ℝ) (w : Space) := mainOp b a - (2:ℝ) • b.prod w

lemma main_apply (b : Frame c tau) (a : ℝ) (x : Space) :
    mainOp b a x = x + (a-1) • b.angularOp x := rfl

lemma P_apply (b : Frame c tau) (a : ℝ) (w x : Space) :
    P b a w x = mainOp b a x - (2:ℝ) • b.prod w x := rfl

lemma green (b : Frame c tau) (a : ℝ) (w x y : Space) :
    ⟪b.R x,P b a w y⟫ = ⟪P b a w x,b.R y⟫ := by
  have h := b.J_green w x y
  rw [b.J_apply,b.J_apply,inner_sub_left,inner_sub_right,b.R_green] at h
  simp only [P_apply,main_apply,inner_sub_left,inner_sub_right,inner_add_left,inner_add_right,
    real_inner_smul_left,real_inner_smul_right,b.angular_green] at h ⊢
  rw [b.R_green x y]
  linarith only [h]

lemma mode_graph (b : Frame c tau) (hf : LineMode (c.upper-X₀) μ f) (j : ℤ) :
    ∃ y, HasGraph b y (mode tau f j) := by
  have hv := b.lines.isUpper
  have he := hf.decay (confines hv)
  have ht := Angle.test tau_pos j
  have h : Angular (mode tau f j) :=
    ⟨mode_smooth tau_pos hf j,mode_period tau_pos f j,mode_mass hv tau_pos hf j,
      by rw [mode,dy_tensor]; exact (localized_tensor tau_pos he ht.der).l2,
      by rw [mode,dy_tensor,dy_tensor]; exact (localized_tensor tau_pos he ht.der.der).l2⟩
  exact h.graph b (mode_image hv tau_pos hf j)

lemma mode_diagonal (hz : (b.B z : Field) = liftLine X₀)
    (hf : LineMode (c.upper-X₀) μ f) {j : ℤ} (hm : Rep m (mode tau f j)) (a : ℝ) (x : Space) :
    ⟪P b a z x,m⟫ = (μ+(j:ℝ)^2*a)*⟪b.R x,m⟫ := by
  obtain ⟨y,hy⟩ := mode_graph b hf j
  have he : b.R y = m := hy.val.eq hm
  have hv : Rep (b.prod z y) (liftLine X₀*mode tau f j) := by
    rw [← hz,← hy.1]
    exact b.prod_ae ..
  have hy' : P b a z y = (μ+(j:ℝ)^2*a) • m := by
    have h := (hy.2.1.add (hy.2.2.smul (a-1))).sub (hv.smul 2)
    rw [mode_angular,
      show ∀ f g l : Field, f+g-l=f-l+g by intros; abel,← linearized,mode_eq hf,
      freq_tau,smul_smul,← add_smul,show μ+(j:ℝ)^2+(a-1)*(j:ℝ)^2=μ+j^2*a by ring] at h
    exact h.eq (hm.smul _)
  rw [← he,← green,hy',real_inner_smul_right,he]

end Tangential.Small
