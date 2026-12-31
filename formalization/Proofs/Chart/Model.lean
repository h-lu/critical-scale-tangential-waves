module
public import Proofs.Chart.Physical

/-! The actual comparison functions as elements of the graph space.
All angular derivatives are identified in that space. -/
@[expose] public noncomputable section
namespace Tangential.Certificate.Chart.Data
open Real Finset Galerkin Tangential.Small
variable {c : Cells} (b : Frame c tau)
variable {v : Data} {s : Bool} (h : v.Checked s) {t u : ℝ}

lemma cont (v : Data) (s : Bool) (f : ℕ → ℕ → ℤ) (t : ℝ) : Continuous (v.W s f t) :=
  (cont_poly _ _ (fun i => (eval_enc 1 1 51 (v.tab s i).length (v.tab s i) f
    (Nat.le_succ _)).continuous) (r t)).div_const _

lemma even (v : Data) (s : Bool) (f : ℕ → ℕ → ℤ) (t : ℝ) : Tangential.Data.Even (v.W s f t) := by
  intro x z
  rw [W_series,W_series,series,series]
  exact sum_congr rfl fun i _ => congrArg (r t^i • ·)
    (congrArg ((D:ℝ)⁻¹ * ·) (chunk_even 51 0 (v.tab s i) f x z))

namespace Checked
include h

lemma modes (t : ℝ) : CutModes (v.W s unit t) (v.W s normal t) (v.W s angle t) :=
  ⟨predict_modes 51 7 (v.u s) (r t),predict_vanish h.trace ..⟩

lemma realize (t : ℝ) : ∃ x, HasGraph b x (v.w s t) :=
  (angular_cut (h.modes t) b.lines.isUpper).graph b ((h.modes t).dom b.lines.isUpper
    (one_mul tau)).image

def vec (t : ℝ) := (h.realize b t).choose

lemma graph (t : ℝ) : HasGraph b (h.vec b t) (v.w s t) := (h.realize b t).choose_spec

lemma point (t : ℝ) (p : Pt) : b.B (h.vec b t) p = v.w s t p := congrFun (h.graph b t).1 p

lemma half (t : ℝ) : shift (v.w s t) π = sign s • v.w s t := by
  ext p
  simp only [shift,w,physical_apply,one_mul,Pi.smul_apply,smul_eq_mul]
  split
  · rw [W_series,W_series,series,series,mul_sum]
    refine sum_congr rfl fun k hk => ?_
    have hh (z : ℝ) : v.term s unit k (p.1/9,z) =
        (D:ℝ)⁻¹ * synth 51 13 unit (atRow (v.tab s k)) (p.1/9,z) :=
      congrArg ((D:ℝ)⁻¹ * ·) (eval_eq 51 (l:=v.tab s k) (n:=13) (h.shape.2 k) _ _)
    rw [hh,hh,smul_eq_mul,smul_eq_mul,mul_left_comm (sign s),mul_left_comm (sign s)]
    congr 2
    simp only [synth,mul_sum]
    refine sum_congr rfl fun j hj => sum_congr rfl fun i hi => ?_
    by_cases he : (-1:ℝ)^j = sign s
    · rw [basis,basis,mul_add,cos_add_nat_mul_pi,he]
      ring
    rw [h.parity (mem_range.mp hk) (mem_range.mp hi) (mem_range.mp hj) he]
    simp
  rw [mul_zero]

lemma grade (t : ℝ) : Grade (sign s) (b.B (h.vec b t)) := by
  rw [(h.graph b t).1]
  have hd := (h.modes t).dom b.lines.isUpper (one_mul tau)
  exact ⟨hd.normal,hd.axial,h.half t⟩

lemma B_le (ht : t ∈ seg) : ‖b.B (h.vec b t)‖ ≤ boxSize s := by
  refine (BoundedContinuousFunction.norm_le (by cases s <;> norm_num [boxSize])).mpr ?_
  intro p
  rw [Real.norm_eq_abs,h.point,w,physical_apply]
  split
  · exact W_bound h ht _
  cases s <;> norm_num [boxSize]

lemma B_move (ht : t ∈ seg) : ‖b.B (h.vec b t)-b.B (h.vec b 0)‖ ≤ nearSize s := by
  refine (BoundedContinuousFunction.norm_le (by cases s <;> norm_num [nearSize])).mpr ?_
  intro p
  simp only [Real.norm_eq_abs,_root_.sub_apply,h.point,w,physical_apply]
  split
  · exact W_move h ht _
  cases s <;> norm_num [nearSize]

lemma B_lip (ht : t ∈ seg) (hu : u ∈ seg) :
    ‖b.B (h.vec b t)-b.B (h.vec b u)‖ ≤ |t-u| := by
  refine (BoundedContinuousFunction.norm_le (abs_nonneg _)).mpr ?_
  intro p
  simp only [Real.norm_eq_abs,_root_.sub_apply,h.point,w,physical_apply]
  split
  · exact W_lip h ht hu _
  simp

def terms (i : ℕ) := place (show Continuous (v.term s angle i) from
  (h.shape.tab angle i).continuous.const_smul _)

lemma k_rep (i : ℕ) : Rep (h.terms i) (physical 1 (v.term s angle i)) := placed _

lemma k_series (t : ℝ) : b.angularOp (h.vec b t) = series 7 h.terms t := by
  have hg := (h.graph b t).2.2
  rw [w,k_cut (h.modes t),show v.W s angle t =
    fun p => series 7 (fun i => v.term s angle i p) t from funext (v.W_series s angle t)] at hg
  exact hg.eq (rep_series (h.k_rep) t)

lemma k_bound (i : ℕ) (hi : i < 7) : ‖h.terms i‖ ≤ v.costK s i :=
  h.angular_upper hi (h.k_rep _)

lemma K_le (ht : t ∈ seg) :
    ‖b.angularOp (h.vec b t)‖ ≤ (if s then 3700 else 280)/1000 := by
  rw [h.k_series]
  exact (series_le ht h.k_bound).trans h.limits.ang

lemma K_move (ht : t ∈ seg) :
    ‖b.angularOp (h.vec b t)-b.angularOp (h.vec b 0)‖ ≤
      2*((if s then 25 else 140)/1000) := by
  rw [h.k_series,h.k_series]
  exact (series_move (n:=6) ht start h.k_bound).trans
    (mul_le_mul_of_nonneg_left h.limits.tailK (by norm_num))

lemma K_lip (ht : t ∈ seg) (hu : u ∈ seg) :
    ‖b.angularOp (h.vec b t)-b.angularOp (h.vec b u)‖ ≤ 2*|t-u| := by
  rw [h.k_series,h.k_series]
  exact (series_lip ht hu h.k_bound).trans
    (mul_le_mul_of_nonneg_right h.limits.kSpeed (abs_nonneg _))

omit h in
lemma K_lower (g : v.Checked true) (hf : v.kfloor = true) :
    35/10 ≤ ‖b.angularOp (g.vec b 0)‖ := by
  have hl := g.angular_lower hf (g.k_rep 0)
  rw [g.k_series]
  have hh := (series_tail (n:=6) start g.k_bound).trans g.limits.tailK
  rw [norm_sub_rev] at hh
  norm_num at hh
  linarith only [hl,hh,norm_le_norm_sub_add (g.terms 0) (series 7 g.terms 0)]

end Checked
end Tangential.Certificate.Chart.Data
