module
public import Proofs.CapSample.Amplitude

/-! Exact traces at the center of a translated, normalized comparison, with both original pairings zero. -/
@[expose] public noncomputable section
namespace Tangential.CapSample
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild PhasePath PhaseOrbit PhaseDisk CapOrbit CapDrift CapField CapTrack

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {p q : PhasePath.Point} {α β K D B C e R L ε I₁ : ℝ} {u v f F G : Field}
    {X Y z : Pt} {i j k m : ℕ} {z₀ : ℝ → Pt} {T J η θ : ℝ}

def shiftPt (t : ℝ) (x : Pt) : Pt := (x.2+t,x.1)

def lens (t η : ℝ) (u : Field) := η⁻¹ • shift (swapField u) t

def trace (d : Built g c A I₀) (h t : ℝ) (v : Field) : Pair :=
  (fun s => v (s,0),fun s => dy v (s,0)/metric d h (t,s))

lemma lens_eq (t η : ℝ) (u : Field) (x : Pt) :
    lens t η u x = η⁻¹*u (shiftPt t x) := rfl

lemma lens_smooth (hu : ContDiff ℝ ∞ u) (t η : ℝ) :
    ContDiff ℝ ∞ (lens t η u) :=
  (smooth_shift (smooth_swap hu) t).const_smul (η⁻¹)

lemma lens_d (hu : ContDiff ℝ ∞ u) (t η : ℝ) (x : Pt) :
    dy (lens t η u) x = η⁻¹*dx u (shiftPt t x) := by
  rw [lens,dy_smul,dy_shift ((smooth_swap hu).differentiable (by simp)),dy_swap]
  rfl

lemma lens_lap (hu : ContDiff ℝ ∞ u) (t η : ℝ) (x : Pt) :
    lap (lens t η u) x = η⁻¹*lap u (shiftPt t x) := by
  rw [lens,lap_smul,lap_shift (c2 (smooth_swap hu)),Pi.smul_apply,smul_eq_mul,shift,lap_swap]
  rfl

lemma trace_eq (w : CylPath.Path d h 1 I) (hf : ContDiffOn ℝ ∞ f g.closed)
    (hi : zed d h I δ t = Z) (η : ℝ) :
    trace d h t (lens t η (CapInterp.diff d h f I δ)) = η⁻¹ • gap d h f t Z := by
  have hu := reg w.valid hf
  have hv := free_reg w δ
  refine Prod.ext (funext fun s => ?_) (funext fun s => ?_)
  · simp only [trace]
    rw [Prod.smul_fst,Pi.smul_apply,smul_eq_mul,gap_first_eq,lens_eq,shiftPt,
      zero_add,CapInterp.diff,Pi.sub_apply,free_eq]
    simp only [hi]
  simp only [trace]
  rw [Prod.smul_snd,Pi.smul_apply,smul_eq_mul,lens_d (CapInterp.diff_reg w hf _),shiftPt,
    zero_add,mul_div_assoc,CapInterp.diff,dx_sub (hu.differentiable (by simp))
      (hv.differentiable (by simp)),Pi.sub_apply,sub_div]
  have he := congrFun (velocity w δ) (t,s)
  simp only [CapField.momentum,Pi.div_apply,WaveSheet.read,Function.comp_apply,at_point,hi] at he
  rw [he]
  rfl

lemma omega_scale (E H : Pair) (a : ℝ) : omega E (a • H) = a*omega E H := by
  rw [omega,omega,← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  simp only [Prod.smul_snd,Prod.smul_fst,Pi.smul_apply,smul_eq_mul]
  ring

lemma Sample.omega_zero (w : Sample d B h f z₀) (t : ℝ) (hq : q ∈ CapProject.axes) :
    omega (column d h (base h t (z₀ t)) q) (gap d h f t (z₀ t)) = 0 := by
  have hp : base h t (z₀ t) ∈ zone I₀ := CapEmbed.in_zone (h*t) (w.disk t)
  rw [← CapSpace.skew_eq (column_sq w.valid hp q) (gap_sq w.valid w.reg (w.disk t) t),
    gap_space w.valid w.reg (w.disk t)]
  obtain ⟨h₁,h₂⟩ := CapProject.test_zero.mp (w.zero t)
  rcases hq with rfl|he
  · exact h₁
  rw [mem_singleton_iff.mp he]
  exact h₂

lemma Sample.normalized (w : Sample d B h f z₀) (u : CylPath.Path d h 1 I)
    (hi : zed d h I δ t = z₀ t) (η : ℝ) (hq : q ∈ CapProject.axes) :
    omega (column d h (base h t (zed d h I δ t)) q)
      (trace d h t (lens t η (CapInterp.diff d h f I δ))) = 0 := by
  rw [trace_eq u w.reg hi,hi,omega_scale,w.omega_zero t hq,mul_zero]

end Tangential.CapSample
