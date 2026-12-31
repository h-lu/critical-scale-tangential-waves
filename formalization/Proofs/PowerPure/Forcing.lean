module
public import Proofs.PowerPure.Chain

/-! One forcing error estimate including the exceptional initial field. -/
@[expose] public noncomputable section
namespace Tangential.PowerPure
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PowerSelect PowerNorm PowerWindow PowerSlice PowerAxis TubeMeasure Deformation PowerForm
open scoped RealInnerProductSpace

variable {g : Geometry} {c : Cells} {h ρ k y Z t T s B K C : ℝ}
  {u V R f : Field} {p : Pt} {P : Wall.Layer.Patch g} {l j n : ℕ}

variable {M : ℝ} {q : Line}

variable {a d : ℝ} {r w v : Field}

variable {z : ℝ} {F H₀ : Solutions} {H : Steps}

variable {e : Focus g c}

variable {D₀ : ℝ} {φ ψ : Line} {N : ℕ}


def size (P : Wall.Layer.Patch g) (e : Focus g c) (n j : ℕ) :=
  fiber g e.ρ (e.H n) (PowerFull.rawY P e n j)

lemma positive (P : Wall.Layer.Patch g) (e : Focus g c) (n j : ℕ) (z : ℝ) :
    0 ≤ size P e n j z := fiber_pos ..

lemma forcing (P : Wall.Layer.Patch g) (hq : Guard e.ρ T M q)
    (hi : PowerFull.box e.ρ T ⊆ PowerWindow.region g e.ρ (e.H n) T)
    (h : Accuracy e T B C n) (hz : z ∈ span e.ρ T) (j : ℕ) :
    |q z * proj (high e n) (PowerFull.rawY P e n j) z - proj e.R (Y P e hq n j) z| ≤
      C/T * size P e n j z := by
  have hs := high_test e
  have b := e.data.setup n
  have hh (j : ℕ) (v : Field) (hv : Continuous v) (hj : Inside g e.ρ (e.H n) v)
      (hc : Bound volume (slice (high e n) z - slice v z) (C/T)) :
      |q z * proj (high e n) (PowerFull.rawY P e n j) z -
        q z * proj v (PowerFull.rawY P e n j) z| ≤ C/T * size P e n j z := by
    rw [← mul_sub,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hq.bound _)).trans
      (PowerSlice.compare b.toTube e.pos (PowerFull.smoothY P e n j)
        (hs.smooth n).continuous hv (inside b (hs.cut n)) hj hc)
  cases j with
  | zero =>
    rw [start]
    exact hh 0 (clipped q e.R) ((hq.reg.1.continuous.comp continuous_fst).mul e.tests.axis.cont)
      (clip_inside hi hq e.R) (h.clipped hq z hz)
  | succ j =>
    rw [later]
    exact hh _ (low e n) ((low_test e).smooth n).continuous
      (inside b ((low_test e).cut n)) (h.ordinary z hz)

lemma amp_bound (P : Wall.Layer.Patch g) (hq : Guard e.ρ T M q) (h : Limited e B n)
    (hB : 0 < B) (hy : Control g e.ρ (e.H n) T (PowerFull.rawY P e n (j+1)) D₀) :
    Bound volume (amp e q n j) (B*D₀) := by
  have hm := (compact_amp hq n j).1.continuous
  have hf := ((fiber_bound hy).scale hB.le).mono (g:=amp e q n j)
    hm.aestronglyMeasurable (by
      filter_upwards with z
      rw [amp,Pi.mul_apply,abs_mul]
      exact ((mul_le_of_le_one_left (abs_nonneg _) (hq.bound z)).trans
        (h P j z).1).trans (le_abs_self _))
  refine from_square (hm.memLp_of_hasCompactSupport (compact_amp hq n j).2)
    (mul_nonneg hB.le (Bound.pos hy)) ?_
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s:=span e.ρ T) (fun z hz => ?_)]
  · exact hf.diag
  rw [amp,Pi.mul_apply,(hq.off _ hz).self_of_nhds,Pi.zero_apply,zero_mul]
  norm_num

end Tangential.PowerPure
