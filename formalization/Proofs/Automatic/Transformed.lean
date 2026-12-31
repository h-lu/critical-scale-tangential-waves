module
public import Proofs.Automatic.Coefficient

@[expose] public noncomputable section
namespace Tangential.Wall.Automatic
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {g : Geometry} {A : ℝ → Field} {a C : ℝ}
namespace OuterScale
variable (s : OuterScale g A a C)

def base (n : ℕ) := s.d.φ * (g.p - (s.b n).u)
def v (n : ℕ) := (s.D n)⁻¹ • (s.base n ∘ s.point n)

lemma base_reg (n) : ContDiff ℝ ∞ (s.base n) :=
  (s.d.mul_smooth (s.d.geo.smooth_p.sub ((s.b n).sol.smooth s.d.geo))).smooth

lemma reg (n) : ContDiff ℝ ∞ (s.v n) :=
  ((s.base_reg n).comp (s.point_reg n)).const_smul (s.D n)⁻¹

variable {n : ℕ} {z : Pt}

lemma v_eq (hz : s.point n z ∈ s.d.O) :
    s.v n z = (g.p (s.point n z) - (s.b n).u (s.point n z))/s.D n := by
  rw [div_eq_inv_mul,v,Pi.smul_apply,smul_eq_mul,Function.comp_apply,base,
    (s.d.identity _ hz).eq_of_nhds,Pi.sub_apply]

lemma q_eq (hz : s.point n z ∈ s.d.O) :
    s.Q n z = s.σ*g.q (s.point n z)/s.D n := by
  rw [Q,Pi.smul_apply,smul_eq_mul,Function.comp_apply,s.d.q_eq hz,div_mul_eq_mul_div]

lemma q_abs (hz : s.point n z ∈ s.d.O) :
    |s.Q n z| = |g.q (s.point n z)|/s.D n := by
  have h : |s.σ| = 1 := (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp
    (by rw [sq_abs,s.unit,one_pow])
  rw [s.q_eq hz,abs_div,abs_mul,h,one_mul,abs_of_pos (s.dp n)]

lemma base_lap {x : Pt} (hx : x ∈ s.d.O) :
    (s.b n).h^3 * lap (s.base n) x =
    (s.b n).h^3 * lap s.d.p x - (g.p x - (s.b n).u x)^2 + g.q x^2 := by
  have he := s.d.geo.isOpen.mem_nhds (s.d.inside hx)
  have hu := (s.b n).sol.2.1.2.contDiffAt he
  have hp := (classical_of_smooth s.d.geo.smooth_p).2.contDiffAt he
  have hb : lap s.d.p x = lap g.p x := local_lap (s.d.identity _ hx)
  rw [base,local_lap (s.d.identity _ hx),lap_sub hp hu,hb]
  linarith only [(s.b n).sol.2.2.2 _ (s.d.inside hx)]

lemma equation (hz : s.point n z ∈ s.d.O) :
    -(s.ε n ^ 2) * lap (s.v n) z = weight z * (s.v n z)^2 - s.coef n z := by
  have hd := s.dp n
  have hk := s.kp
  have hl : lap (s.v n) z = (s.D n)⁻¹ * (weight z * (s.D n^2 / g.κ s.y^2) *
      lap (s.base n) (s.point n z)) := by
    rw [v,lap_smul,Pi.smul_apply,smul_eq_mul,s.point_lap (c2 (s.base_reg n))]
  have hq : s.Q n z * s.Q n z = g.q (s.point n z)^2 / s.D n^2 := by
    rw [← sq,s.q_eq hz,div_pow,mul_pow,s.unit,one_mul]
  rw [hl,s.v_eq hz,coef,Pi.mul_apply,Pi.add_apply,Pi.mul_apply,hq,error,Pi.smul_apply,
    smul_eq_mul,Function.comp_apply,shift,s.ε_sq]
  field_simp
  linarith only [congrArg (fun y => weight z*y) (s.base_lap (n:=n) hz)]

end OuterScale

end Tangential.Wall.Automatic
