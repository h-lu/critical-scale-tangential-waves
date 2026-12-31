module
public import Proofs.PhaseProjection.Nonzero
public import Proofs.FrozenFull

/-! Identification and normalization of the nontrivial Cartesian differential by the frozen kernel. -/
@[expose] public noncomputable section
namespace Tangential.PhaseProjection
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PhasePath PhaseOrbit PhaseLaw PhaseLinear PhaseLinear.Built PhaseBracket
open PhaseDecay hiding wave

variable {g : Geometry} {c : Cells} {A : ℝ → Field}
  {I t s y : ℝ} {p q : Point} {u v : Data} {k : Point → ℝ}

def harmonic (a : ℝ) := fun t : ℝ => cos (a*t)

lemma harmonic_second (a t : ℝ) :
    deriv (deriv (harmonic a)) t = -a^2 * harmonic a t := by
  have h (x : ℝ) : HasDerivAt (fun z : ℝ => a*z) a x := by
    simpa using (hasDerivAt_id' x).const_mul a
  have hd : deriv (harmonic a) = fun z => -sin (a*z) * a := funext fun x => (h x).cos.deriv
  rw [hd,harmonic]
  refine ((h t).sin.neg.mul_const a).deriv.trans ?_
  ring

variable (d : PhaseBuild.Built g c A I)

lemma resonance (y : ℝ) :
    BoundedJacobi (Frozen.U c (g.κ y) 0 0)
      (tensor (column d y) (harmonic (PhaseLinear.level g c y))) := by
  refine ⟨?_,?_,fun x => ?_⟩
  · obtain ⟨B,hB⟩ := column_bound d y
    exact ⟨B,fun x _ => by
      rw [tensor,abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans (hB _)⟩
  · exact ((column_smooth d y).of_le (by simp : (2:ℕ∞ω) ≤ ∞) |>.comp contDiff_fst).mul
      (by unfold harmonic; fun_prop)
  have hh : Frozen.U c (g.κ y) 0 0 x = lower g c y x.1 := by
    simp [Frozen.U,Frozen.profile,Cells.F,Cells.w₀,liftLine,lower,Geometry.B₀]
    ring
  simp only [lap,dx_tensor,dy_tensor,Pi.add_apply,tensor,harmonic_second,hh]
  linear_combination harmonic (PhaseLinear.level g c y) x.2 * equation d y x.1

theorem multiple (y : ℝ) : ∃ a : ℝ, a ≠ 0 ∧
    ∀ s, column d y s = a * g.φpath c 1 y s := by
  obtain ⟨a,b,he⟩ := (Frozen.zero d.act (d.geo.pos y) 0 _).mp (resonance d y)
  have hh (s : ℝ) : column d y s = a * g.φpath c 1 y s := by
    simpa only [tensor,harmonic,Geometry.φpath,d.geo.path_one,mul_zero,cos_zero,sin_zero,
      mul_one,one_mul,add_zero,mul_comm a] using he (s,0)
  exact ⟨a,fun hz => column_ne d y (funext fun s => by rw [hh,hz,zero_mul]; rfl),hh⟩

include d in
lemma unit (y : ℝ) : (∫ s : ℝ, g.φpath c 1 y s ^ 2) = 1 := by
  have hk := d.geo.pos y
  have hp := third_pos hk
  have he : (g.κ y ^ (1/6:ℝ))^2 = third (g.κ y) := by
    rw [← rpow_mul_natCast hk.le,third]
    norm_num
  simp only [Geometry.φpath,d.geo.path_one,mul_pow,he]
  rw [integral_const_mul,Measure.integral_comp_mul_left (fun s => c.φ s ^ 2),
    smul_eq_mul,abs_of_pos (inv_pos.mpr hp),d.act.lines.lower_mode.2.1,
    mul_one,mul_inv_cancel₀ hp.ne']

lemma even (y s : ℝ) : column d y (-s) = column d y s := by
  obtain ⟨a,_,he⟩ := multiple d y
  simp only [he,Geometry.φpath,mul_neg,d.act.lines.phi_even]

end Tangential.PhaseProjection
