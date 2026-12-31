module
public import Proofs.PowerFull.Step

/-! The terminal energy of the full chain and its retained initial mass. -/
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

lemma endpoint (b : Model c W R ρ k d) {x y : PowerForm.D} (ht : 0 ≤ t)
    (h : Step mass b.A k x y ⊤ t) (hy : length mass y ≤ B) :
    length b.A x ≤ k*B+t := by
  have hk := b.shift
  have hb := (length_nonneg _ _).trans hy
  apply divide_length b.metric (by positivity)
  have ha := le_of_abs_le (h x (Submodule.mem_top))
  have hv := (mass_metric.bound y x).trans (mul_le_mul hy (b.norm x) (length_nonneg ..) hb)
  linarith only [ha,mul_le_mul_of_nonneg_left hv hk.le]

lemma terminal (P : Wall.Layer.Patch g) (e : Focus g c) (hT : 1 ≤ T) (hM : 0 < M)
    (hq : Guard e.ρ T M q)
    (hi : box e.ρ T ⊆ PowerWindow.region g e.ρ (e.H n) T)
    (hc : ∀ p ∈ box e.ρ T, Close e T n p)
    (hx : Control g e.ρ (e.H n) T (rawX P e n j) B)
    (hw : Control g e.ρ (e.H n) T (rawX P e n (j+1)) B) :
    length (PowerRank.model e).A (X P e hq n j) ≤ (e.C+1+rate e.ρ M)*B := by
  have h := rate_pos e.pos hM
  have ht : 0 < T := lt_of_lt_of_le zero_lt_one hT
  have hb := Bound.pos hx
  refine (endpoint (PowerRank.model e) (by positivity : 0 ≤ rate e.ρ M * B / T)
    (step P e ht hM hq hi hc hx hw)
    (cut_bound hq _ (Bound.restrict hw (Measure.restrict_mono hi le_rfl)))).trans ?_
  rw [add_mul (e.C+1)]
  exact add_le_add le_rfl (div_le_self (by positivity) hT)

lemma initial (P : Wall.Layer.Patch g) (e : Focus g c) (hT : 4 ≤ T)
    (hq : Guard e.ρ T M q) (ha : 8 * powerSize e.K 0 0 ≤ e.t*T) (n : ℕ) :
    e.ρ/2 ≤ length mass (X P e hq n 0) := by
  refine retain P (e.data.solution n) e.pos e.data.pos (wall (e.data.walls n)) hT hq
    ((e.data.chain n).smoothX 0) (e.row n).norm ?_ ha
  simpa only [pow_zero] using (e.row n).high 0 (Nat.zero_le _) 0 (Nat.zero_le _)

end Tangential.PowerFull
