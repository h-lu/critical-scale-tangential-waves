module
public import Proofs.Jet.Source

@[expose] public noncomputable section
namespace Tangential.Wall.Jet
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {g : Geometry} {c : Cells}

def principal (g : Geometry) (c : Cells) : Sheet :=
  fun y z => g.B₀ c.upper y (dot2 (g.normal y) z)

lemma normal_value (hg : g.Admissible) (c : Cells) (y s : ℝ) :
    principal g c y (s • g.normal y) = g.B₀ c.upper y s := by
  simp [principal,Arc.dot_right,Arc.mag_dot,hg.frame.n_unit]

lemma principal_smooth (hc : c.Lines) (g : Geometry) (y : ℝ) :
    ContDiff ℝ ∞ (principal g c y) := by
  have hv := hc.2.2.2.1
  unfold principal Geometry.B₀ dot2
  apply contDiff_const.mul
  refine hv.comp (f:=fun z : Pt => third (g.κ y) *
    ((g.normal y).1 * z.1 + (g.normal y).2 * z.2)) ?_
  fun_prop

lemma principal_pos (hg : g.Admissible) (hc : c.Lines) (y : ℝ) (z : Pt) :
    0 < principal g c y z :=
  mul_pos (twoThirds_pos (hg.pos y)) (hc.isUpper.pos _)

lemma principal_nice (hg : g.Admissible) (hc : c.Lines) : Nice (principal g c) := by
  obtain ⟨B,hB⟩ := hc.1.2.2
  obtain ⟨t,ht⟩ := hg.k_max
  have ht' := hg.pos t
  have hp := twoThirds_pos ht'
  refine ⟨principal_smooth hc g,2*g.κ t+twoThirds (g.κ t)*(|B|+1),by positivity,1,
    fun y z => ?_⟩
  have hn := hg.frame.n_unit y
  have hd : |dot2 (g.normal y) z| ≤ 2*‖z‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs]
    refine le_trans ?_ (pow_le_pow_left₀ (Arc.mag_nonnegative _) (mag_le_norm z) _)
    rw [mag_sq]
    have he : (g.normal y).1^2 + (g.normal y).2^2 = 1 := by rw [← mag_sq,hn,one_pow]
    unfold dot2
    linarith only [sq_nonneg ((g.normal y).1*z.2-(g.normal y).2*z.1),
      congrArg (· * (z.1^2+z.2^2)) he]
  have hb := twoThirds_pos (hg.pos y)
  have hl : twoThirds (g.κ y) ≤ twoThirds (g.κ t) :=
    Real.rpow_le_rpow (hg.pos y).le (ht y) (by norm_num)
  rw [pow_one,abs_of_pos (principal_pos hg hc y z),principal,Geometry.B₀,add_mul]
  refine le_trans (mul_le_mul_of_nonneg_left
    (sub_le_iff_le_add'.mp (abs_le.mp (hB _)).2) hb.le) ?_
  rw [mul_add,abs_mul,abs_of_pos (third_pos (hg.pos y)),← mul_assoc,
    mul_comm (twoThirds _),Blowup.factor (hg.pos y)]
  apply add_le_add
  · rw [mul_comm 2]
    rw [mul_assoc]
    exact mul_le_mul (ht y) (hd.trans (mul_le_mul_of_nonneg_left (norm_le z) (by norm_num)))
      (abs_nonneg _) ht'.le
  exact (mul_le_mul hl (le_trans (le_abs_self _) (le_add_of_nonneg_right zero_le_one))
    ((abs_nonneg _).trans (hB 0)) hp.le).trans (le_mul_of_one_le_right (by positivity) (one_le _))

end Tangential.Wall.Jet
