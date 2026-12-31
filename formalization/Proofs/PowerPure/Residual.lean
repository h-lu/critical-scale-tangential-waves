module
public import Proofs.PowerPure.Error

/-! The scalar residual vanishes outside the tangential interval and is controlled inside it. -/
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


def residual (P : Wall.Layer.Patch g) (e : Focus g c) (hq : Guard e.ρ T M q)
    (n j : ℕ) : Line := fun z =>
  target e z * amp e q n j z - e.ρ^2 * deriv (deriv (amp e q n j)) z -
    e.d * proj e.R (Y P e hq n j) z

lemma second_mul (hq : ContDiff ℝ ∞ q) (hφ : ContDiff ℝ ∞ φ) (z : ℝ) :
    deriv (deriv (q*φ)) z = deriv (deriv q) z * φ z +
      2 * deriv q z * deriv φ z + q z * deriv (deriv φ) z := by
  have a := hq.differentiable (by simp)
  have b := hφ.differentiable (by simp)
  have c := (show ContDiff ℝ ∞ (deriv q) from hq.deriv').differentiable (by simp)
  have d := (show ContDiff ℝ ∞ (deriv φ) from hφ.deriv').differentiable (by simp)
  have he : deriv (q*φ) = fun t => deriv q t * φ t + q t * deriv φ t := by
    ext t
    exact ((a t).hasDerivAt.mul (b t).hasDerivAt).deriv
  rw [he]
  exact (((c z).hasDerivAt.mul (b z).hasDerivAt).add
    ((a z).hasDerivAt.mul (d z).hasDerivAt)).deriv.trans (by ring)

lemma residual_off (P : Wall.Layer.Patch g) (hq : Guard e.ρ T M q)
    (hz : z ∉ span e.ρ T) (n j : ℕ) : residual P e hq n j z = 0 := by
  have ha : amp e q n j =ᶠ[𝓝 z] 0 := by
    filter_upwards [hq.off _ hz] with t ht
    simp only [amp,Pi.mul_apply,ht,Pi.zero_apply,zero_mul]
  rw [residual,outside P hq hz,ha.self_of_nhds,ha.deriv.deriv_eq,deriv_zero,deriv_zero]
  simp

lemma gap_pos (e : Focus g c) : 0 < e.d := (PowerRank.model e).shift.trans e.data.gap

lemma point (P : Wall.Layer.Patch g) (hT : 0 < T) (hM : 0 < M)
    (hB : 0 < B) (hC : 0 < C) (hq : Guard e.ρ T M q)
    (hi : PowerFull.box e.ρ T ⊆ PowerWindow.region g e.ρ (e.H n) T)
    (h : Accuracy e T B C n) (hz : z ∈ span e.ρ T) (j : ℕ) :
    |residual P e hq n j z| ≤
      cost e.ρ M B C e.d/T * (size P e n (j+1) z + size P e n j z) := by
  rw [residual,amp,second_mul hq.reg.1 (PowerAxis.smooth e n j),Pi.mul_apply]
  exact estimate hT (gap_pos e) hC hB hM (equation P e n j z)
    (hq.bound _) (hq.first _) (hq.second _) (h.coeff z hz).1 (h.coeff z hz).2
    (h.limited P j z).1 (h.limited P j z).2 (forcing P hq hi h hz j) (positive ..) (positive ..)

end Tangential.PowerPure
