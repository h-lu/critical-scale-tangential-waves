module
public import Proofs.Tangent.Current

/-! Reading the stress derivative at the minimum along the analytic
axis chart, before reparametrizing by physical length. -/
public noncomputable section
namespace Tangential
open Tangent Galerkin Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace
variable {c : Cells} {T a u : ℝ} {W v : Field} {F : ℝ → Field} {P : Line}

lemma Tangent.Flow.flip (h : Flow c T W v a) :
    Flow c T (shift W (T/2)) (shift v (T/2)) a := by
  refine ⟨h.cell.shift _,h.period.shift _,h.core.rotate _,h.even.shift_half h.core.period,?_⟩
  rw [A,K,lap_shift (c2 h.core.smooth),dy_shift (h.cell.1.1.differentiable (by decide)),
    dy_shift (diff_dy h.cell.1.1)]
  ext x
  exact congrFun h.eq (x.1,x.2+T/2)

lemma Tangent.Flow.scale (h : Flow c T W v a) (r : ℝ) :
    Flow c T W (r • v) (r*a) := by
  refine ⟨h.cell,h.period,h.core.smul _,fun s z => by simp [h.even s z],?_⟩
  ext p
  have he := congrFun h.eq p
  simp only [A,lap_smul,Pi.add_apply,Pi.neg_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply] at he ⊢
  linear_combination r * he

namespace Galerkin.Frame
variable {b : Frame c T} {g : ℝ → ℝ × H T} {h : AxisOrbit c W T} {y : H T}

lemma Velocity.flow (h : AxisOrbit c W T)
    (hy : b.Velocity (b.input (h.core b.lines)) a y) :
    Flow c T W (b.B y) a := by
  let w := h.core b.lines
  let f := (-2*a) • (⟨_,w.good.angular⟩ : D T)
  have hf : b.J (b.input w) y = D.embed f := by
    rw [hy.linear,b.angularOp_input]
    exact (map_smul D.embed _ _).symm
  exact ⟨h.cell,h.least.2.1,b.jacobi_core w f hf,hy.even,(b.J_classical w y f hf).2⟩

lemma AxisRoot.stress_deriv (hg : b.AxisRoot h g)
    (hd : HasDerivAt g (a,y) (c.signal W 0)) :
    HasDerivAt (fun t => b.stressRead (g t))
      (∫ s, b.B y (s,0)*dy (dy W) (s,0)) (c.signal W 0) := by
  let w := h.core b.lines
  let x := b.input w
  have hv := hg.tangent hd
  have hf := hv.flow h
  have he : b.prod x x = x := by
    have hh := ((b.axisEq_iff _ _ _).mp (b.axisEq_base h)).2.2
    rw [equationMap,b.principal_one,sub_eq_zero] at hh
    exact hh.symm
  have hh := (hv.derivatives he hg.value hd).1
  rw [hf.value b.lines b.pos (h.even.dy_zero w.good.diff)]
  unfold massZ at hh
  rw [b.angularOp_input,b.R_input,pair_of_ae (b.R_ae _) (D.ae _),
    pair_of_ae (D.ae _) (D.ae _)] at hh
  have hw : Core T W := w.good
  rw [← k_pair b.pos hf.core hw,← k_pair b.pos hw hw]
  exact hh

end Galerkin.Frame

namespace ValleyPath
variable (h : ValleyPath c F P)
include h

lemma flow (hu : u ∈ Ioo 0 c.lineValue) : ∃ a v, Flow c (P u) (F u) v a ∧
    deriv P u = -(P u)*a ∧
    deriv (c.pathStress F) u = ∫ s, v (s,0)*dy (dy (F u)) (s,0) := by
  have hw := h.solution u hu
  obtain ⟨b⟩ := frame h.lines hw.least.1
  obtain ⟨g,hg,_,h1,he⟩ := h.chart hu b
  obtain ⟨a,y,hd,hy⟩ := hg.velocity
  have hs := hg.stress_deriv hd
  have hh := hg.root
  rw [h.coordinate u hu] at hd hs hh
  refine ⟨a,b.B y,hy.flow hw.toAxisOrbit,?_,?_⟩
  · have hr : HasDerivAt (fun t => (g t).1) a u :=
      (ContinuousLinearMap.fst ℝ ℝ (H (P u))).hasFDerivAt.comp_hasDerivAt u hd
    have hD := ((hasDerivAt_const u (P u)).div hr (show (g u).1 ≠ 0 by rw [h1]; norm_num))
      |>.congr_of_eventuallyEq (f₁:=P) (he.mono fun _ hv => hv.2.2)
    simpa only [h1,zero_mul,zero_sub,one_pow,div_one,neg_mul] using hD.deriv
  apply HasDerivAt.deriv
  apply hs.congr_of_eventuallyEq
  filter_upwards [hh,he,isOpen_Ioo.mem_nhds hu] with t ht ht' hi
  have hp := (h.solution _ hi).cell
  rw [ht'.2.1] at hp
  rw [Cells.pathStress,ht'.2.1]
  exact (b.read_physical ht'.1 ((b.axisEq_iff _ _ _).mp ht).2.2 hp).1

end ValleyPath
end Tangential
