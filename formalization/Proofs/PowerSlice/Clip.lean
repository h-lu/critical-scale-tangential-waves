module
public import Proofs.PowerSlice.Distance

/-! Truncating the limiting normal direction costs only one inverse window length. -/
@[expose] public noncomputable section
namespace Tangential.PowerSlice
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PowerSelect PowerNorm PowerWindow TubeMeasure Deformation ModeIntegral
open scoped RealInnerProductSpace

variable {g : Geometry} {c : Cells} {h ρ k y Z t T s B K C : ℝ}
  {u V R f : Field} {p : Pt} {P : Wall.Layer.Patch g} {l j n : ℕ}

variable {M : ℝ} {q : Line}

variable {a d : ℝ} {r w v : Field}

variable {z : ℝ} {F H₀ : Solutions} {H : Steps}


def clipped (q : Line) (R : Field) : Field := fun p => q p.1*R p

lemma clip_inside (hi : PowerFull.box ρ T ⊆ PowerWindow.region g ρ h T)
    (hq : Guard ρ T M q) (R : Field) : Inside g ρ h (clipped q R) := by
  intro p hp
  have hx : p.1 ∉ span ρ T := fun ha => hp (hi (a:=(p.1,p.1)) ⟨ha,ha⟩).1
  rw [clipped,(hq.off _ hx).self_of_nhds,Pi.zero_apply,zero_mul]

lemma delta (hρ : 0 < ρ) (hT : 0 < T) (hq : Guard ρ T M q) (s : ℝ) :
    |q s - 1| ≤ 8 / (ρ*T) * |s| := by
  by_cases hs : |s| ≤ ρ*T/4
  · rw [hq.one _ hs,sub_self,abs_zero]
    positivity
  have he : 2 ≤ 8/(ρ*T)*|s| := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < ρ*T)]
    linarith only [not_le.mp hs]
  exact (abs_sub _ _).trans ((by norm_num; linarith [hq.bound s] : |q s|+|1| ≤ (2:ℝ)).trans he)

lemma clip_bound (hρ : 0 < ρ) (hT : 0 < T) (hq : Guard ρ T M q)
    (hr : Continuous R) (hh : Bound volume (fun s => s*R (s,z)) B) :
    Bound volume (slice (clipped q R) z - slice R z) (8 / (ρ*T) * B) := by
  have hc : Continuous (clipped q R) := (hq.reg.1.continuous.comp continuous_fst).mul hr
  refine (hh.scale (by positivity : 0 ≤ 8 / (ρ*T))).mono
    ((slice_cont hc z).sub (slice_cont hr z)).aestronglyMeasurable ?_
  filter_upwards with s
  change |q s * R (s,z) - R (s,z)| ≤ |8 / (ρ*T) * (s * R (s,z))|
  rw [← sub_one_mul,abs_mul,abs_mul,abs_of_pos (by positivity : 0 < 8 / (ρ*T)),
    abs_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (delta hρ hT hq s) (abs_nonneg _)

lemma distance {D : ℝ} (ha : Bound volume (slice v z - slice R z) B)
    (hb : Bound volume (slice w z - slice R z) D) :
    Bound volume (slice v z - slice w z) (B+D) := by
  simpa only [sub_sub_sub_cancel_right] using ha.sub hb

end Tangential.PowerSlice
