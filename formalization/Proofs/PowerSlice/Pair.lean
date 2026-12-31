module
public import Proofs.PowerSlice.Clip

/-! Slice estimates for differences of projections and their tangential derivatives. -/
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


lemma compare (b : Tube g h) (hρ : 0 < ρ) (hf : ContDiff ℝ ∞ f)
    (hv : Continuous v) (hw : Continuous w)
    (hi : Inside g ρ h v) (hj : Inside g ρ h w)
    (hd : Bound volume (slice v z - slice w z) B) :
    |proj v f z - proj w f z| ≤ B * fiber g ρ h f z := by
  have ha := component b hρ hf hf.continuous (PowerFull.value f) z
  have hb : IntegrableOn (fun s => slice f z s * slice v z s) (normal g ρ h) :=
    ha.mem.integrable_mul (on_fiber b hρ z hv)
  have hc : IntegrableOn (fun s => slice f z s * slice w z s) (normal g ρ h) :=
    ha.mem.integrable_mul (on_fiber b hρ z hw)
  rw [read hi,read hj,← integral_sub hb hc,mul_comm]
  simp_rw [← mul_sub]
  exact ha.cross (hd.restrict Measure.restrict_le_self)

lemma derivative (hρ : 0 < ρ) (hf : ContDiff ℝ ∞ f)
    (hr : ContDiff ℝ ∞ r) (hc : Cut ρ h r) (z : ℝ) :
    deriv (proj r f) z = proj r (dy f) z + proj (dy r) f z := by
  rw [projected_derivative hf hr hc hρ]
  have hi := (hc.mul (dy f)).int hρ ((dy_smooth hf).continuous.mul hr.continuous) z
  have hj := (hc.tangent.mul f).int hρ (hf.continuous.mul (dy_smooth hr).continuous) z
  exact integral_add hi hj

lemma derivative_bound (b : Reflection.Setup g h R) (hρ : 0 < ρ)
    (hf : ContDiff ℝ ∞ f) (hr : ContDiff ℝ ∞ r) (hc : Cut ρ h r)
    (hb : Bound volume (slice r z) B) (hd : Bound volume (slice (dy r) z) C) :
    |deriv (proj r f) z| ≤ (B+C)*fiber g ρ h f z := by
  rw [derivative hρ hf hr hc,add_mul]
  exact (abs_add_le _ _).trans (add_le_add
    (projected b.toTube hρ hf (dy_smooth hf).continuous (PowerFull.tangent f)
      (inside b hc) hb)
    (projected b.toTube hρ hf hf.continuous (PowerFull.value f)
      (inside b hc.tangent) hd))

end Tangential.PowerSlice
