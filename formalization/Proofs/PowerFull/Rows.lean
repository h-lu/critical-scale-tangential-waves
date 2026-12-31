module
public import Proofs.PowerFull.Endpoint

/-! Simultaneous window bounds for either recurrence, including one more forward step. -/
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
variable {N : ℕ}

structure Row (P : Wall.Layer.Patch g) (e : Focus g c) (T B : ℝ) (n N : ℕ) : Prop where
  inc : box e.ρ T ⊆ PowerWindow.region g e.ρ (e.H n) T
  near : ∀ p ∈ box e.ρ T, Close e T n p
  full : ∀ j ≤ N+1, Control g e.ρ (e.H n) T (rawX P e n j) B
  pure : ∀ j ≤ N+1, Control g e.ρ (e.H n) T (rawY P e n j) B

def base (e : Focus g c) := 2*price e.ρ e.K

lemma base_pos (e : Focus g c) : 0 < base e :=
  mul_pos zero_lt_two (price_pos e.pos e.size)

lemma rows (P : Wall.Layer.Patch g) (e : Focus g c) (N l : ℕ) :
    ∀ᶠ n in atTop, Row P e (4^l) (PowerSpace.budget (base e) N l) n N := by
  have hm : PowerSpace.budget (price e.ρ e.K) (N+1) l ≤ PowerSpace.budget (base e) N l := by
    unfold PowerSpace.budget base
    simp only [Nat.cast_add,Nat.cast_one]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [mul_assoc 2,mul_left_comm 2]
    exact mul_le_mul_of_nonneg_left (by linarith [Nat.cast_nonneg (α:=ℝ) N])
      (price_pos e.pos e.size).le
  filter_upwards [eventually_ge_atTop (N+1),eventually_ge_atTop l,box_inc e (4^l),
    close e (T:=4^l) (by positivity)] with n hn hl hi hc
  have hx (j : ℕ) (hj : j ≤ N+1) :
      Control g e.ρ (e.H n) (4^l) (rawX P e n j) (PowerSpace.budget (base e) N l) :=
    Bound.weaken (control P (e.data.solution n) e.pos e.data.pos e.size
      (wall (e.data.walls n)) ((e.data.chain n).smoothX j) hj
      ((e.row n).high j (hj.trans hn) l hl)) hm
  refine ⟨hi,hc,hx,?_⟩
  rintro (_|j) hj
  · unfold rawY
    rw [(e.data.chain n).start]
    exact hx 0 hj
  have hj' : j ≤ N+1 := by omega
  exact Bound.weaken (control P (e.data.solution n) e.pos e.data.pos e.size
    (wall (e.data.walls n)) ((e.data.chain n).smoothY (j+1)) hj'
    ((e.row n).low j (hj'.trans hn) l hl)) hm

end Tangential.PowerFull
