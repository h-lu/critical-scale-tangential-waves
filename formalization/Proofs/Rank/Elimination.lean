module
public import Proofs.Rank.Machine
public import Waves.Normal

/-! The state q records a quadratic form (x, y, z)/d and its determinant t/d.
The second variable is the moment still to be accumulated. The next d
is the pivot numerator, so no divisions or sign choices occur in the test. -/
@[expose] public noncomputable section
namespace Tangential.Rank

def Valid (q : Matrix) : Prop := 0 < q.d ∧ q.x*q.z-q.y^2=q.t*q.d

def form (q : Matrix) (u h : ℝ) :=
  (q.x*u^2+2*q.y*u*h+q.z*h^2)/(q.d : ℝ)

lemma init_valid (i : Input) : Valid (initial i) := by
  norm_num [initial,Valid,H,P]

variable {q : Matrix} {a b l r : ℤ}

lemma Valid.of_shift (hq : Valid q) (h : 0 < (shift q a b l r).d) : Valid (shift q a b l r) := by
  refine ⟨h,?_⟩
  dsimp only [Tangential.Rank.shift]
  linear_combination b^2 * hq.2

set_option maxHeartbeats 800000 in
lemma Valid.le (hq : Valid q) (h : 0 < (shift q a b l r).d) (u v w : ℝ) :
    form (shift q a b l r) v w ≤
      form q u (w+l*u+r*v) + a*(u^2+v^2) + 2*b*u*v := by
  have hd : 0 < (q.d : ℝ) := by exact_mod_cast hq.1
  have hp : 0 < ((shift q a b l r).d : ℝ) := by exact_mod_cast h
  have he : (q.x:ℝ)*q.z-(q.y:ℝ)^2=q.t*q.d := by exact_mod_cast hq.2
  let k : ℝ := q.y+q.z*l
  let p : ℝ := (shift q a b l r).d
  have hid : (q.d : ℝ)*p*(form q u (w+l*u+r*v) + a*(u^2+v^2) + 2*b*u*v -
      form (shift q a b l r) v w) = (p*u+((q.d:ℝ)*b+k*r)*v+k*w)^2 := by
    unfold form p
    field_simp
    dsimp only [shift,k]
    push_cast
    linear_combination (r*v+w)^2 * he
  apply sub_nonneg.mp
  exact nonneg_of_mul_nonneg_right (hid.symm ▸ sq_nonneg _) (mul_pos hd hp)

lemma Valid.finish (hq : Valid q) (h : 0 ≤ q.x) (v : ℝ) : 0 ≤ form q v 0 := by
  have := hq.1
  simp [form]
  positivity

end Tangential.Rank
