module
public import Proofs.PhaseGraph.Disk
public import Proofs.Graph.Forced

/-! Uniform decay on the fixed cylinder for a nonlinear wave and a forced Jacobi field. -/
@[expose] public noncomputable section
namespace Tangential.PhaseDecay
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Galerkin PhaseGraph PhaseDisk
open scoped RealInnerProductSpace

variable {c : Cells} {T r a B M : ℝ} {x y : H T} {u : Field}
variable (b : Frame c T)

def Bound (u : Field) (a B : ℝ) := ∀ p : Pt, |u p| ≤ B * exp (-a*|p.1|)

def cost (a M B : ℝ) := B * exp (a*(a^2+|M|+1))

lemma unstretch (hr : 0 < r) (hu : Bound (stretch r u) a B) : Bound u a B := by
  intro p
  simpa only [stretch_apply,mul_inv_cancel_left₀ hr.ne'] using hu (p.1,r⁻¹*p.2)

lemma sup (r : ℝ) (hx : ‖b.B x‖ ≤ M) : Uniform univ (stretch r (b.B x)) M :=
  fun p _ => ((b.B x).norm_coe_le_norm (stretchPt r p)).trans hx

lemma wave (hr : 0 < r) (he : b.equationMap r x = 0) (ha : 0 < a)
    (hB : 0 < B) (hx : ‖b.B x‖ ≤ B) :
    Bound (b.B x) a (cost a B B) := by
  have hh := b.physical_equation hr (mul_div_cancel₀ T hr.ne') he
  have hw : Uniform univ (fun p => stretch r (b.B x) p / 2) B := by
    intro p _
    rw [abs_div,abs_of_pos (show (0:ℝ) < 2 by norm_num)]
    linarith [sup b r hx p trivial]
  refine unstretch hr (forced_exp (g:=0) b.lines.isUpper hh.1 hw hB ha (sup b r hx)
    (fun p => by simp only [Pi.zero_apply,abs_zero]; positivity) ?_)
  intro p
  simp only [Pi.zero_apply]
  linarith only [hh.2 p]

lemma equation (hr : 0 < r) (hx : Core T (b.B x)) (w : D T)
    (hy : op b r x y = D.embed w) :
    ∀ p, lap (stretch r (b.B y)) p =
      2*(c.upper p.1 - stretch r (b.B x) p)*stretch r (b.B y) p - stretch r w.val p := by
  obtain ⟨d⟩ := frame b.lines (div_pos b.pos hr)
  have he := mul_div_cancel₀ T hr.ne'
  have ht := transport b d hr he x y
  rw [hy,mass_embed b hr,physical b d hr he hx] at ht
  have hh := (d.J_classical _ _ _ ht.symm).2
  rw [PhaseGraph.read b d hr] at hh
  intro p
  have hp := congrFun hh p
  simp only [A,Pi.add_apply,Pi.neg_apply,Pi.smul_apply,Pi.mul_apply,smul_eq_mul,liftLine] at hp
  change -_ + 2 * (_ * _) = 2 * (_ * _) + stretch r w.val p at hp
  linarith only [hp]

lemma linear (hr : 0 < r) (hx : Core T (b.B x)) (w : D T)
    (hy : op b r x y = D.embed w) (ha : 0 < a)
    (hB : 0 < B) (hm : ‖b.B x‖ ≤ M) (hn : ‖b.B y‖ ≤ B) (hw : Bound w.val a B) :
    Bound (b.B y) a (cost a M B) := by
  obtain ⟨d⟩ := frame b.lines (div_pos b.pos hr)
  have hh := forced b d hr (mul_div_cancel₀ T hr.ne') hx w hy
  exact unstretch hr (forced_exp b.lines.isUpper (smooth_stretch (hh.smooth.of_le (by simp)) r) (sup b r hm)
    hB ha (sup b r hn) (fun p => hw (stretchPt r p)) (equation b hr hx w hy))

end Tangential.PhaseDecay
