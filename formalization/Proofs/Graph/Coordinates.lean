module
public import Proofs.Graph.Domain

/-! Comparison of the graph norm with the fixed-period Hilbert norm
under tangential dilation, in both directions. -/
public noncomputable section
namespace Tangential
open Galerkin MeasureTheory
variable {T r : ℝ} {c : Cells} {f : Field}

lemma graphNorm_nonneg (v : GraphJet) : 0 ≤ graphNorm v := by
  simp only [graphNorm,l2Norm]
  positivity

lemma Core.graph_estimate (hf : Core tau f) (hc : c.Lines) :
    graphNorm (graphJet f) ≤ 28*N tau (A c.upper f) := by
  obtain ⟨b⟩ := frame hc tau_pos
  let u : D tau := ⟨_,hf⟩
  have he (i : Fin 7) : N tau (graphData f i) ≤ 4*N tau (A c.upper f) := by
    have h := b.component_bound i u
    rw [D.norm,b.input_norm,D.entry_val] at h
    exact h
  have eq : graphNorm (graphJet f) = N tau (graphData f 0) + N tau (graphData f 1) +
      N tau (graphData f 2) + N tau (graphData f 3) + N tau (graphData f 4) +
      N tau (graphData f 5) + N tau (graphData f 6) := rfl
  rw [eq]
  linarith only [he 0,he 1,he 2,he 3,he 4,he 5,he 6]

lemma Core.unstretch (hf : Core tau (Tangential.stretch r f)) (hr : 0 < r) (he : r*tau = T) :
    Core T f := by
  have hh : r⁻¹*T = tau := by rw [← he,inv_mul_cancel_left₀ hr.ne']
  simpa only [stretch_inv hr] using hf.stretch hh

namespace Galerkin.Frame
variable (b : Frame c T)

theorem graph_upper (hr : 0 < r) (he : r*tau = T) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : H T, Core T (b.B x) →
      graphNorm (graphJet (stretch r (b.B x))) ≤ C * ‖x‖ := by
  refine ⟨28*Real.sqrt r⁻¹*(‖b.principal r‖+1),by positivity,fun x hx => ?_⟩
  apply ((hx.stretch he).graph_estimate b.lines).trans
  let u : D T := ⟨_,hx⟩
  have hn : N T (A c.upper (b.B x) + (r^2-1) • K (b.B x)) = ‖b.principal r x‖ := by
    have hh := b.principal_input r u
    rw [show b.input u = x from b.represented hx] at hh
    rw [hh,D.norm]
    rfl
  have hl : L2Cell (some T) (A c.upper (b.B x) + (r^2-1) • K (b.B x)) :=
    (b.speedCore r u).good.l2
  rw [A_stretch,massNorm_stretch hl hr he,hn,← mul_assoc,mul_assoc _ (‖_‖+1)]
  exact mul_le_mul_of_nonneg_left (((b.principal r).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right one_pos.le) (norm_nonneg _))) (by positivity)

theorem graph_lower (hr : 0 < r) (he : r*tau = T) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : H T, Core T (b.B x) →
      ‖x‖ ≤ C * graphNorm (graphJet (stretch r (b.B x))) := by
  obtain ⟨C,hC,h⟩ := graph_bound b.lines.isUpper r⁻¹
  have hv : r⁻¹*T = tau := by rw [← he,inv_mul_cancel_left₀ hr.ne']
  refine ⟨Real.sqrt (r⁻¹)⁻¹*C,by positivity,fun x hx => ?_⟩
  have hh := h _ (hx.stretch he).domain
  have hn : ‖x‖ = N T (A c.upper (b.B x)) := by
    have h' := b.input_norm ⟨_,hx⟩
    rw [b.represented hx] at h'
    exact h'
  have hs := massNorm_stretch hh.1 (inv_pos.mpr hr) hv
  rw [graphOp_eq,← A_stretch,stretch_inv hr] at hs
  rw [hn,hs,← graphOp_eq,mul_assoc]
  exact mul_le_mul_of_nonneg_left hh.2 (Real.sqrt_nonneg _)

lemma bounded_of_graph (b : Frame c tau) (hf : ContDiff ℝ 2 f)
    (hp : Period f tau) (hg : GraphDomain (graphJet f)) : BoundedField f := by
  obtain ⟨C,hC,h⟩ := graph_bound b.lines.isUpper 1
  have hi := (h _ hg).1
  rw [graphOp_eq,one_pow,sub_self,zero_smul,add_zero] at hi
  have hh := b.B_of_image hf hp hg.squares.1 hi.coeFn_toLp
  rw [← hh]
  exact ⟨‖b.B (hi.toLp _)‖,fun x _ => (b.B (hi.toLp _)).norm_coe_le_norm x⟩

end Galerkin.Frame
end Tangential
