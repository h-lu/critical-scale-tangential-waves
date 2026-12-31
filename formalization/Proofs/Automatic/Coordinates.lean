module
public import Proofs.Automatic.Box

@[expose] public noncomputable section
namespace Tangential.Wall.Automatic
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

open Blowup
variable {g : Geometry} {A : ℝ → Field} {a C : ℝ} {f : Field}
namespace OuterScale
variable (s : OuterScale g A a C)

def D (n : ℕ) := |g.q (s.X n)|
def dir := direction s.d.geo s.y
def frame (z : Pt) := (s.σ / g.κ s.y) • turn s.dir (bend z)
def point (n : ℕ) (z : Pt) := Blowup.move (s.X n) (s.D n) (s.frame z)
def ε (n : ℕ) := Real.sqrt (((s.b n).h / s.D n)^3 * g.κ s.y^2)
def shift (n : ℕ) := ((s.b n).h / s.D n)^3 * s.D n

lemma kp : 0 < g.κ s.y := s.d.geo.pos _
lemma dp (n) : 0 < s.D n := s.pos n
lemma ep (n) : 0 < s.ε n :=
  Real.sqrt_pos.mpr (mul_pos (pow_pos (div_pos (s.b n).hp (s.dp n)) _) (sq_pos_of_pos s.kp))
lemma ε_sq (n) : s.ε n^2 = ((s.b n).h / s.D n)^3 * g.κ s.y^2 :=
  Real.sq_sqrt (mul_pos (pow_pos (div_pos (s.b n).hp (s.dp n)) _) (sq_pos_of_pos s.kp)).le
lemma ε_limit : Tendsto s.ε atTop (𝓝 0) := by
  simpa using! ((s.ratio.pow 3).mul_const (g.κ s.y^2)).sqrt
lemma shift_limit : Tendsto s.shift atTop (𝓝 0) := by
  simpa using! (s.ratio.pow 3).mul s.small

lemma frame_reg : ContDiff ℝ ∞ s.frame :=
  ((turn_smooth s.dir).comp bend_reg).const_smul _
lemma point_reg (n) : ContDiff ℝ ∞ (s.point n) := (Blowup.move_smooth _ _).comp s.frame_reg

lemma focus : Focus g s.D s.X s.y s.σ := by
  refine ⟨s.d.geo,s.dp,tendsto_nhdsWithin_iff.mpr ⟨s.small,Eventually.of_forall s.dp⟩,
    s.center,?_⟩
  apply tendsto_const_nhds.congr
  intro n
  rw [eq_div_iff (s.dp n).ne',D,← s.sign,← mul_assoc,← sq,s.unit,one_mul]

lemma inside : ∀ᶠ n in atTop, ∀ z ∈ box, s.point n z ∈ s.d.O := by
  have hi := s.focus.moves_uniform (box_compact.image s.frame_reg.continuous)
    (s.d.opened.mem_nhds (s.d.at_curve s.y))
  exact hi.mono fun n hn z hz => hn _ (mem_image_of_mem _ hz)

lemma point_zero (n) : s.point n 0 = s.X n := by
  simp [point,frame,bend_zero,turn,Blowup.move]

lemma point_lap (hf : ContDiff ℝ 2 f) (n : ℕ) (z : Pt) :
    lap (f ∘ s.point n) z = weight z * (s.D n^2 / g.κ s.y^2) * lap f (s.point n z) := by
  let t := s.D n*(s.σ / g.κ s.y)
  have he : s.point n = Blowup.move (s.X n) t ∘ turn s.dir ∘ bend := by
    funext p
    simp [point,Blowup.move,frame,smul_smul,t]
  have ht := lens_smooth hf (s.X n) t
  rw [he]
  change lap ((lens (s.X n) t f ∘ turn s.dir) ∘ bend) z = _
  rw [lap_bend (ht.comp ((turn_smooth _).of_le (by simp))),lap_turn _ ht,lens_lap hf]
  simp only [Function.comp_apply,lens,Pi.smul_apply,smul_eq_mul,t,mul_pow,div_pow,s.unit]
  ring

lemma projection (z) : s.σ * fderiv ℝ s.d.q (g.γ s.y) (s.frame z) = (bend z).1 := by
  have he : fderiv ℝ s.d.q (g.γ s.y) = fderiv ℝ g.q (g.γ s.y) :=
    (s.d.identity _ (s.d.at_curve s.y)).fderiv_eq
  have hn : g.κ s.y • g.normal s.y = grad g.q (g.γ s.y) := smul_inv_smul₀ s.kp.ne' _
  rw [he,gradient_apply ((s.d.geo.frame.q_at (s.d.geo.mem _)).differentiableAt (by simp)),
    ← hn,Arc.dot_left,frame,Arc.dot_right,dir,Blowup.projection,
    ← mul_assoc,← mul_assoc,show s.σ*g.κ s.y*(s.σ/g.κ s.y) = 1 by
      have hp := s.kp
      field_simp
      exact s.unit,one_mul]

end OuterScale

end Tangential.Wall.Automatic
