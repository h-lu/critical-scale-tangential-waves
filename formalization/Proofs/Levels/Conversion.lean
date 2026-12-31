module
public import Proofs.Levels.Basis

@[expose] public noncomputable section
namespace Tangential.Wall.System
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {g : Geometry} {h a : ℝ} {u : Field} (b : System g h u)
  {x : graph g.Ω} {v : Jet}

lemma diagonal (hv : Rep x v) : b.B x x = g.Q h u v + b.offset * g.mass v := by
  have hm := b.coeff hv.val
  have hi : Integrable (fun p => g.potential h u p * v.1 p ^ 2) (μ g.Ω) := by
    have hw := ((Lp.memLp _).ae_eq hm).integrable_mul hv.form.2.1
    simpa only [Pi.mul_apply,sq,mul_assoc] using! hw
  have hx := hv.form.2.2.1.integrable_sq
  have hy := hv.form.2.2.2.integrable_sq
  have hg : Integrable (fun p => h^2 * (v.2.1 p ^ 2 + v.2.2 p ^ 2)) (μ g.Ω) :=
    (hx.add hy).const_mul _
  rw [b.components,inner_eq hm hv.val,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq,sq_eq hv.x,sq_eq hv.y,hv.mass]
  unfold Geometry.Q form Geometry.mass sqMass
  rw [integral_add hg hi,integral_const_mul,integral_add hx hy]
  simp only [Pi.mul_apply,sq,mul_assoc]

def forcing (a : ℝ) (x : graph g.Ω) : H g.Ω :=
  (h^2)⁻¹ • (a • J g.Ω x - mult b.w (J g.Ω x))

def density (g : Geometry) (h : ℝ) (u : Field) (a : ℝ) : Field :=
  fun p => (a - g.potential h u p) / h^2

lemma forcing_eq {f : Field} (hf : ⇑(J g.Ω x) =ᵐ[μ g.Ω] f) :
    ⇑(b.forcing a x) =ᵐ[μ g.Ω] density g h u a * f := by
  have hi := (Lp.coeFn_sub ..).trans (((Lp.coeFn_smul a _).trans
    (hf.const_smul a)).sub (b.coeff hf))
  apply (Lp.coeFn_smul ..).trans
  filter_upwards [hi] with p hp
  simp only [Pi.smul_apply,Pi.mul_apply,Pi.sub_apply,smul_eq_mul,density] at hp ⊢
  rw [hp,div_eq_mul_inv]
  ring

lemma poisson : b.Eigen x a ↔ Poisson x (b.forcing a x) := by
  unfold Eigen Poisson
  apply forall_congr'
  intro y
  have hp := b.positive
  rw [b.components,forcing,real_inner_smul_left,inner_sub_left,real_inner_smul_left,
    ← div_eq_inv_mul,eq_div_iff (by positivity : h^2 ≠ 0)]
  constructor <;> intro he <;> linarith only [he]

include b in
lemma smooth_density (a : ℝ) : ContDiffOn ℝ ∞ (density g h u a) g.closed :=
  (contDiffOn_const.sub b.smooth).div_const _

lemma point_iff (hh : 0 < h) (a : ℝ) (f : Field) (p : Pt) :
    -lap f p = density g h u a p * f p ↔ g.P h u f p = a * f p := by
  unfold density Geometry.P
  field_simp
  constructor <;> intro he <;> linarith only [he]

end Tangential.Wall.System
