module
public import Proofs.PowerAxis.Amplitude

/-! The comparison sequence starts with the same truncated wave and then uses the fixed axis. -/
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


def amp (e : Focus g c) (q : Line) (n j : ℕ) := q * profile e n j

lemma compact_amp (hq : Guard e.ρ T M q) (n j : ℕ) : compactLine (amp e q n j) :=
  ⟨hq.reg.1.mul (PowerAxis.smooth e n j),hq.reg.2.mul_right⟩

def Y (P : Wall.Layer.Patch g) (e : Focus g c) (hq : Guard e.ρ T M q) (n : ℕ) :
    ℕ → PowerForm.D
  | 0 => PowerFull.X P e hq n 0
  | j+1 => pure (PowerRank.model e).rapid (compact_amp hq n j)

lemma scalar (P : Wall.Layer.Patch g) (hq : Guard e.ρ T M q) (n j : ℕ) :
    Y P e hq n (j+1) ∈ PowerForm.scalar e.R := scalar_pure (PowerRank.model e).rapid (compact_amp hq n j)

lemma start (P : Wall.Layer.Patch g) (hq : Guard e.ρ T M q) (n : ℕ) (z : ℝ) :
    proj e.R (Y P e hq n 0) z = q z *
      proj (clipped q e.R) (PowerFull.rawY P e n 0) z := by
  simp only [Y,PowerFull.X,proj,cut_apply,tensor,clipped,
    PowerFull.rawY,(e.data.chain n).start,PowerFull.rawX,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with s
  ring

lemma later (P : Wall.Layer.Patch g) (hq : Guard e.ρ T M q) (n j : ℕ) (z : ℝ) :
    proj e.R (Y P e hq n (j+1)) z =
      q z * proj (low e n) (PowerFull.rawY P e n (j+1)) z := by
  rw [Y,proj_pure _ e.axis.2.2.1,PowerAxis.project P e]
  rfl

lemma outside (P : Wall.Layer.Patch g) (hq : Guard e.ρ T M q)
    (hz : z ∉ span e.ρ T) (n j : ℕ) : proj e.R (Y P e hq n j) z = 0 := by
  cases j with
  | zero => rw [start,(hq.off _ hz).self_of_nhds,Pi.zero_apply,zero_mul]
  | succ j => rw [later,(hq.off _ hz).self_of_nhds,Pi.zero_apply,zero_mul]

end Tangential.PowerPure
