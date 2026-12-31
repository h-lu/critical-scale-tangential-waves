module
public import Proofs.ModeChart.Sample

/-! Cartesian bounds on interior balls of radius hK, retaining the exponential dependence on the normal center. -/
@[expose] public noncomputable section
namespace Tangential.ModeChart
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection ModeBounds ModePeak Wall
open _root_.Tangential.Geometry

variable {g : Geometry} {h a c C L D δ M K t s y S : ℝ} {p q x : Pt} {f V : Field}

variable {b : Bounds L} {A : ℝ}

variable (P : Layer.Patch g)

def localized (P : Layer.Patch g) (S : ℝ) (f : Field) := S • (P.φ*f)

def amplitude {L : ℝ} (b : Bounds L) (D A s : ℝ) :=
  exp (L*(A+D+1)+b.a*(b.B+D-|s|))

def expense {L : ℝ} (b : Bounds L) (D s : ℝ) := b.C * (1+(|s|+D)) + b.K

lemma expense_pos (b : Bounds L) (hD : 0 < D) (s : ℝ) :
    0 < expense b D s := by
  have := b.Cpos
  have := b.Kpos
  unfold expense; positivity

namespace Sample
variable (v : Sample g h V f b y S)
include v

lemma smooth : ContDiff ℝ ∞ (localized P S f) := (P.mul_smooth v.reg.smooth).smooth.const_smul S

lemma ball (hn : Near g h D K) (hp : |h*p.2| ≤ g.r₀/4) (ht : |p.1-y| ≤ h*A)
    (hx : dist x (chart g h p) ≤ h*K) :
    |localized P S f x| ≤ amplitude b D A p.2 ∧
    |h^2 * lap (localized P S f) x| ≤ expense b D p.2 * amplitude b D A p.2 := by
  obtain ⟨q,hq,rfl,h₁,h₂⟩ := hn p hp x hx
  have he : q ∈ cover g h := core_mem v.reg.step.geo hq q.1
  have hy : |q.1-y| ≤ h*(A+D) := by
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp ht,abs_le.mp h₁]
  have hs : |q.2| ≤ |p.2|+D := by linarith only [h₂,abs_sub_abs_le_abs_sub q.2 p.2]
  have hz : b.a*(b.B-|q.2|) ≤ b.a*(b.B+D-|p.2|) := by
    apply mul_le_mul_of_nonneg_left _ b.apos.le
    rw [abs_sub_comm] at h₂
    linarith only [h₂,abs_sub_abs_le_abs_sub p.2 q.2]
  have ha : |S*g.tubeField h f q| ≤ amplitude b D A p.2 :=
    (v.amp hq hy).trans (exp_le_exp.mpr (add_le_add
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) b.Lpos.le) hz))
  have hf := (v.force he hy).trans
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (add_le_add le_rfl hz)) b.Kpos.le)
  have hv := (v.reg.walls.upper q he).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hs) b.Cpos.le)
  have hl := ModePeak.germ P he f
  rw [localized,Pi.smul_apply,smul_eq_mul,hl.eq_of_nhds,lap_smul,Pi.smul_apply,smul_eq_mul,
    local_lap hl]
  refine ⟨ha,?_⟩
  rw [show h^2 * (S * lap f (chart g h q)) =
    V (chart g h q) * (S*g.tubeField h f q) - S * TubeLap.op h V f (chart g h q)
    by rw [TubeLap.op,show g.tubeField h f q = f (chart g h q) from rfl]; ring]
  apply (abs_sub _ _).trans
  rw [abs_mul,expense,add_mul]
  have hpos := (abs_nonneg _).trans hv
  exact add_le_add (mul_le_mul hv ha (abs_nonneg _) hpos) hf

end Sample

end Tangential.ModeChart
