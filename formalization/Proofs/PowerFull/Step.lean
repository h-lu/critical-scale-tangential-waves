module
public import Proofs.PowerFull.Equation

/-! Small variational error for each forward power on a common window. -/
@[expose] public noncomputable section
namespace Tangential.PowerFull
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PowerSelect PowerNorm PowerWindow TubeMeasure ModeScale
open scoped RealInnerProductSpace

variable {g : Geometry} {c : Cells} {h ρ k y Z t T s B K C : ℝ}
  {u V R f : Field} {p : Pt} {P : Wall.Layer.Patch g} {l j n : ℕ}

variable {M : ℝ} {q : Line}

variable {a d : ℝ} {r w v : Field}

open PowerForm ModeWeak
variable {W : Field}


open PowerSpace

def rate (ρ M : ℝ) := 2*cost ρ M*testCost ρ

lemma cost_pos (hM : 0 < M) (ρ : ℝ) : 0 < cost ρ M := by
  unfold cost
  positivity

lemma rate_pos (hρ : 0 < ρ) (hM : 0 < M) : 0 < rate ρ M := by
  have := cost_pos hM ρ
  unfold rate testCost
  positivity

lemma point (P : Wall.Layer.Patch g) (e : Focus g c) (hq : Guard e.ρ T M q)
    (hp : p ∈ PowerWindow.region g e.ρ (e.H n) T) (hc : Close e T n p) (j : ℕ) (v : Field) :
    |residual e.ρ (e.C+1) (Deformation.potential c e.W) (met e n)
      (rawX P e n j) (rawX P e n (j+1)) v q p| ≤
      cost e.ρ M / T * |(envelope (rawX P e n j) + envelope (rawX P e n (j+1))) p| *
        |envelope v p| := by
  rw [Pi.add_apply,abs_of_nonneg (add_nonneg (nonneg _ _) (nonneg _ _)),
    abs_of_nonneg (nonneg v p)]
  have h₁ := le_add_of_nonneg_right (a:=envelope (rawX P e n j) p)
    (nonneg (rawX P e n (j+1)) p)
  have h₂ := le_add_of_nonneg_left (a:=envelope (rawX P e n (j+1)) p)
    (nonneg (rawX P e n j) p)
  exact estimate hc (equation P e hp j) (abs_mask hq p) (mask_dx hq p) (mask_dy hq p)
    ((value _ _).trans h₁) ((normal _ _).trans h₁) ((tangent _ _).trans h₁)
    ((value _ _).trans h₂) (value _ _) (normal _ _) (tangent _ _)

lemma step (P : Wall.Layer.Patch g) (e : Focus g c) (hT : 0 < T) (hM : 0 < M)
    (hq : Guard e.ρ T M q)
    (hi : box e.ρ T ⊆ PowerWindow.region g e.ρ (e.H n) T)
    (hc : ∀ p ∈ box e.ρ T, Close e T n p)
    (hx : Control g e.ρ (e.H n) T (rawX P e n j) B)
    (hw : Control g e.ρ (e.H n) T (rawX P e n (j+1)) B) :
    Step mass (PowerRank.model e).A (e.C+1) (X P e hq n j) (X P e hq n (j+1)) ⊤
      (rate e.ρ M * B / T) := by
  intro v _
  unfold X
  rw [integral (PowerRank.model e) (metric_smooth e.data.geo e.ρ (e.H n) (e.L n))]
  have hf := (Bound.add hx hw).restrict (Measure.restrict_mono hi le_rfl)
  have hv := (test_bound (PowerRank.model e) v).restrict (Measure.restrict_le_self
    (s:=box e.ρ T) (μ:=volume))
  refine (hf.against hv (div_nonneg (cost_pos hM e.ρ).le hT.le) ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem (compact_box _ _).measurableSet] with p hp
    exact point P e hq (hi hp) (hc p hp) j v
  unfold rate
  ring

end Tangential.PowerFull
