module
public import Proofs.Graph.Components

/-! The bounded continuous representative on the entire covering plane. -/
@[expose] public noncomputable section
namespace Tangential
open Galerkin MeasureTheory Filter
open scoped Topology
variable {T : ℝ} {c : Cells}

abbrev SupField := BoundedContinuousFunction Pt ℝ
namespace Galerkin.Frame
variable (b : Frame c T)

def onCore : D T →ₗ[ℝ] SupField where
  toFun x := BoundedContinuousFunction.ofNormedAddCommGroup x.val x.good.diff.continuous
    (Real.sqrt (2*T⁻¹+4)*‖b.input x‖) fun p => by
      rw [Real.norm_eq_abs,b.input_norm]
      exact (x.good.regular b.pos b.lines.isUpper).sup_bound b.lines p
  map_add' _ _ := BoundedContinuousFunction.ext fun _ => rfl
  map_smul' _ _ := BoundedContinuousFunction.ext fun _ => rfl

def B := b.onCore.extendOfNorm b.input

lemma sup_onCore (x : D T) : ‖b.onCore x‖ ≤ Real.sqrt (2*T⁻¹+4)*‖b.input x‖ := by
  apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
  intro p
  rw [Real.norm_eq_abs,b.input_norm]
  exact (x.good.regular b.pos b.lines.isUpper).sup_bound b.lines p

lemma B_input (x : D T) : b.B (b.input x) = b.onCore x :=
  LinearMap.extendOfNorm_eq b.input_dense ⟨_,b.sup_onCore⟩ x
lemma B_val (x : D T) : (b.B (b.input x) : Field) = x.val := by rw [b.B_input]; rfl

lemma B_bound (x : H T) : ‖b.B x‖ ≤ Real.sqrt (2*T⁻¹+4)*‖x‖ :=
  LinearMap.norm_extendOfNorm_apply_le b.input_dense _ b.sup_onCore x

lemma at_point (p : Pt) : Continuous fun x => b.B x p :=
  (BoundedContinuousFunction.evalCLM ℝ p).continuous.comp b.B.continuous

lemma period (x : H T) : Period (b.B x) T := by
  funext p
  refine b.input_dense.induction_on (p:=fun y => b.B y (p.1,p.2+T) = b.B y p) x
    (isClosed_eq (b.at_point _) (b.at_point _)) ?_
  intro y
  rw [b.B_input]
  exact congrFun y.good.period p

lemma in_mass {x : H T} {f : ℕ → D T} (h : Tendsto (fun n => b.input (f n)) atTop (𝓝 x)) :
    InMass (some T) (fun n => (f n).val) (b.B x) := by
  have hh := (b.R.continuous.tendsto _).comp h
  simp only [Function.comp_def,b.R_input] at hh
  refine InMass.identify (fun n => (f n).good.l2) hh (fun p => ?_)
  have ht := ((b.at_point p).tendsto _).comp h
  simp only [Function.comp_def,b.B_input] at ht
  exact ht

lemma R_ae (x : H T) :
    (b.R x : Field) =ᵐ[volume.restrict (region (some T))] (b.B x : Field) := by
  obtain ⟨f,hf⟩ := b.approximate x
  have hh := (b.R.continuous.tendsto _).comp hf
  simp only [Function.comp_def,b.R_input] at hh
  have he := tendsto_nhds_unique hh (b.in_mass hf).tendsto
  rw [he]
  exact (b.in_mass hf).last.coeFn_toLp

lemma B_l2 (x : H T) : L2Cell (some T) (b.B x) := (Lp.memLp (b.R x)).ae_eq (b.R_ae x)

lemma input_mass {x : H T} {f : ℕ → D T} (h : Tendsto (fun n => b.input (f n)) atTop (𝓝 x))
    {g : Field} (hg : (x : Field) =ᵐ[volume.restrict (region (some T))] g) :
    InMass (some T) (fun n => A c.upper (f n).val) g := by
  have hl := (Lp.memLp x).ae_eq hg
  refine ⟨fun n => ((f n).good.operator b.lines.isUpper).l2,hl,?_⟩
  rw [show hl.toLp g = x from Lp.ext (hl.coeFn_toLp.trans hg.symm)]
  exact h

end Galerkin.Frame
end Tangential

