module
public import Proofs.Mixture.Gaussian

/-! The Gaussian average estimate with b = 9/10. A cubic correction
has derivative equal to the centered quadratic in s² from the
completion of the square. Thus only one flux is needed. -/
@[expose] public noncomputable section
namespace Tangential.Mixture
open Set MeasureTheory
open scoped ContDiff

def b₀ : ℝ := 9/10
def B₀ : ℝ := 23/18
def C₀ : ℝ := 392/2025
lemma b_pos : 0 < b₀ := by norm_num [b₀]
lemma B_pos : 0 < B₀ := by norm_num [B₀]
lemma C_pos : 0 < C₀ := by norm_num [C₀]

def poly (y s : ℝ) := -(98/1125)*s^3 + (28*y/45-196/2025)*s
def dpoly (y s : ℝ) := -(98/1125)*3*s^2 + (28*y/45-196/2025)

def core (w : Field) (y : ℝ) : Field :=
  fun x => poly y x.1 - dx w x - b₀*x.1*w x
def dcore (w : Field) (y : ℝ) : Field :=
  fun x => dpoly y x.1 - dx (dx w) x - (b₀*w x + b₀*x.1*dx w x) - b₀*x.1*core w y x

variable {w : Field} {c : Cells}
lemma poly_deriv (y s : ℝ) : HasDerivAt (poly y) (dpoly y s) s := by
  convert (((hasDerivAt_id' s).fun_pow 3).const_mul (-(98/1125))).fun_add
    ((hasDerivAt_id' s).const_mul (28*y/45-196/2025)) using 1 <;> try rfl
  norm_num [dpoly]; ring

lemma flux_deriv (ha : Axial w) (y z s : ℝ) :
    HasDerivAt (fun t => rho b₀ t * core w y (t,z))
      (rho b₀ s * dcore w y (s,z)) s := by
  have hd := (dx_smooth ha.smooth).differentiable (by simp)
  have he := ((poly_deriv y s).fun_sub (slice_x hd (s,z))).fun_sub
    (((hasDerivAt_id' s).const_mul b₀).fun_mul (slice_x ha.diff (s,z)))
  convert (rho_deriv b₀ s).fun_mul he using 1 <;> try rfl
  unfold dcore core
  dsimp only
  ring

lemma core_bound (y : ℝ) (h : NormalBound w) (hx : NormalBound (dx w)) :
    NormalBound (core w y) :=
  ((((NormalBound.const (-(98/1125))).mul (NormalBound.fst.pow 3)).add
    ((NormalBound.const (28*y/45-196/2025)).mul NormalBound.fst)).sub hx).sub
    (((NormalBound.const b₀).mul NormalBound.fst).mul h)

lemma dcore_bound (y : ℝ) (h : NormalBound w) (hx : NormalBound (dx w))
    (hxx : NormalBound (dx (dx w))) : NormalBound (dcore w y) := by
  have hd : NormalBound (liftLine (dpoly y)) :=
    ((NormalBound.const (-(98/1125)*3)).mul (NormalBound.fst.pow 2)).add
      (NormalBound.const (28*y/45-196/2025))
  have ha := (NormalBound.const b₀).mul NormalBound.fst
  exact ((hd.sub hxx).sub (((NormalBound.const b₀).mul h).add (ha.mul hx))).sub
    (ha.mul (core_bound y h hx))

lemma flux_integral (hw : c.NormalizedDeficit w) (hc : c.Lines) (y z : ℝ) :
    (∫ s, rho b₀ s * dcore w y (s,z)) = 0 ∧
      Integrable (fun s => rho b₀ s * dcore w y (s,z)) := by
  have hh := hw.higher hc 2
  have h := (NormalDecay.of_higher hh).bound
  have hx := (NormalDecay.of_higher hh.2.1).bound
  have hxx := (NormalDecay.of_higher hh.2.1.2.1).bound
  have hi := ((rho_decay b_pos).mul (dcore_bound y h hx hxx)).slice z
  have hg := ((rho_decay b_pos).mul (core_bound y h hx)).slice z
  exact ⟨integral_eq_zero_of_hasDerivAt_of_integrable (flux_deriv (hw.axial hc) y z) hi hg,hi⟩

lemma square (hw : c.NormalizedDeficit w) (hc : c.Lines) (y : ℝ) (x : Pt) :
    dy (dy w) x ≤ (B₀-2*y)*w x + (y^2+C₀) + dcore w y x := by
  have he := (hw.2.2 x).2
  rw [lap,Pi.add_apply] at he
  have hp := mul_le_mul_of_nonneg_right (hc.V_upper x.1) (hw.nonneg x)
  have hh := sq_nonneg (w x-y-(14/45-7/25*x.1^2))
  unfold dcore core poly dpoly B₀ C₀ b₀
  linarith only [he,hp,hh]

end Tangential.Mixture

