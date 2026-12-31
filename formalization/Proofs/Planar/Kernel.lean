module
public import Proofs.Planar.Span

/-! Bounded Jacobi fields over a nonconstant periodic solution
are translation fields, with no restriction on their own period. -/
public noncomputable section
namespace Tangential
open Set Filter Galerkin
variable {c : Cells} {F : ℝ → Field} {P : Line} {u T L a : ℝ} {W v w : Field}

lemma AxisOrbit.bounded (h : AxisOrbit c W T) (hc : c.Lines) (hw : Core T w)
    (ha : a ≠ 0) (hj : SlowJacobi (c.U W) (physicalVariation W w a))
    (hs : c.signal w 0 = 1) (hv : SlowJacobi (c.U W) v) (hb : BoundedField v) :
    ∃ b : ℝ, v = b • dy W := by
  have hd := (h.cell.core hc.isUpper h.least.2.1).second
  obtain ⟨r,b,he⟩ := h.span hc hj ((hc.variation_signal ..).trans hs) hv
  have ht := (hb.sub (hd.decay.bounded.scalar b)).sub (hw.decay.bounded.scalar r)
  rw [he,add_sub_cancel_left,physicalVariation,smul_add,add_sub_cancel_left,smul_smul] at ht
  have hh := ht.drift hd.period h.least.1
    (h.least.varies.dy_ne (h.cell.1.1.differentiable (by decide)))
  rw [(mul_eq_zero.mp hh).resolve_right ha,zero_smul,add_zero] at he
  exact ⟨b,he⟩

namespace ValleyPath
variable (h : ValleyPath c F P)
include h

lemma period_regular (hu : u ∈ Ioo 0 c.lineValue) : deriv P u ≠ 0 := by
  have hi := h.stress_bij.1 hu
  have hd := ((h.analytic_period (h.inv_mem hi)).differentiableAt.hasDerivAt.comp _
    (h.inv_analytic hi).2).deriv
  change deriv (c.lengthH F P) _ = _ at hd
  rw [h.inv_left hu] at hd
  exact left_ne_zero_of_mul ((h.period_law _ hi).ne ∘ hd.trans)

lemma bounded_valley (hu : u ∈ Ioo 0 c.lineValue)
    (hv : SlowJacobi (c.U (F u)) v) (hb : BoundedField v) :
    ∃ b : ℝ, v = b • dy (F u) := by
  have hw := h.solution u hu
  obtain ⟨b⟩ := frame h.lines hw.least.1
  obtain ⟨g,hg,_,h1,he⟩ := h.chart hu b
  obtain ⟨a,y,hd,hy⟩ := hg.velocity
  rw [h.coordinate u hu] at hd
  have hr : HasDerivAt (fun t => (g t).1) a u :=
    (ContinuousLinearMap.fst ℝ ℝ (H (P u))).hasFDerivAt.comp_hasDerivAt u hd
  have hD := ((hasDerivAt_const u (P u)).div hr (show (g u).1 ≠ 0 by rw [h1]; norm_num))
    |>.congr_of_eventuallyEq (f₁:=P) (he.mono fun _ hv => hv.2.2)
  have ha : a ≠ 0 := by
    intro hz
    exact h.period_regular hu (by simpa only [hz,mul_zero,zero_mul,sub_self,zero_div] using hD.deriv)
  let w := hw.toAxisOrbit.core b.lines
  let f := (-2*a) • (⟨_,w.good.angular⟩ : D (P u))
  have hf : b.J (b.input w) y = D.embed f := by
    rw [hy.linear,b.angularOp_input]
    exact (map_smul D.embed _ _).symm
  have hk := b.jacobi_core w f hf
  exact hw.toAxisOrbit.bounded h.lines hk ha
    (hw.cell.variation b.lines hw.least.2.1 hk (a:=a) (b.J_classical w y f hf).2) hy.signal hv hb

lemma bounded_jacobi (hw : PositiveCell c.upper W) (hl : Least W L)
    (hv : SlowJacobi (c.U W) v) (hb : BoundedField v) :
    ∃ b : ℝ, v = b • dy W := by
  obtain ⟨Z,hz,s,hs⟩ := hl.center_cycle h.lines hw
  let u := c.signal Z (L/2)
  have hu : u ∈ Ioo 0 c.lineValue := hz.mem_interval h.lines
  have he : shift W (-(s+P u/2)) = F u := by
    have hZ : crestPath F P u = Z := (h.center hz).1
    rw [hs,← hZ,crestPath,← shift_add,← shift_add,show -(s+P u/2)+s+P u/2 = 0 by ring,shift_zero]
  obtain ⟨B,hB⟩ := hb
  have hh := hv.rotate (t:=-(s+P u/2)) ⟨B,fun x _ => hB _ trivial⟩
  rw [he] at hh
  obtain ⟨a,ha⟩ := h.bounded_valley hu hh ⟨B,fun x _ => hB _ trivial⟩
  rw [← he,dy_shift (hw.1.1.differentiable (by decide))] at ha
  refine ⟨a,?_⟩
  change shift v _ = shift (a • dy W) _ at ha
  simpa only [← shift_add,add_neg_cancel,shift_zero] using congrArg (fun f => shift f (s+P u/2)) ha

theorem repeat_kernel (hw : PositiveCell c.upper W) (hl : Least W L)
    (ht : 0 < T) (hp : Period W T) (v : Field) :
    CellKernel (some T) (c.U W) v ↔ ∃ b : ℝ, v = b • dy W := by
  constructor
  · intro hv
    exact h.bounded_jacobi hw hl (hv.slow h.lines hw) (h.lines.kernel_bounded hw hv)
  rintro ⟨a,rfl⟩
  exact (hw.dy_kernel h.lines.isUpper (show Allowed (some T) W from ⟨ht,hp⟩)
    (show FiniteEnds (some T) W from ht)).smul a

end ValleyPath
end Tangential
