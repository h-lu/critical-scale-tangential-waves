module
public import Proofs.Spectral.Compression

/-! An explicit error matrix. The diagonal reserve dominates its
row sums even with the coarse bound of 200 retained modes. -/
@[expose] public noncomputable section
namespace Tangential.Spectral.Plan
open Certificate Finset

def correct (p : Plan) : Rect.Vec := fun i => (p.vec i:ℝ)/(3*scale)
def factor (p : Plan) : Rect.Mat := fun l i => (p.root l i:ℝ)
def margin (p : Plan) : Rect.Vec :=
  fun i => 9*scale*((scale:ℝ)*Rect.kinetic p.freq p.shift index i - p.diag i)

def discrepancy (p : Plan) (U : Field) : Rect.Mat := fun i j =>
  (p.entry i j:ℝ) + 9*scale*((scale:ℝ)*Rect.B U index i j - comp p.b i j) -
    scale*((scale:ℝ)*Rect.B (U*U) index i j - comp p.c i j) +
    ∑ l ∈ range p.n, Rect.weights index l*((scale:ℝ)^2*
      (Rect.B U index l i*Rect.B U index l j) - (comp p.b l i:ℝ)*comp p.b l j)

def target (p : Plan) (U : Field) :=
  Rect.matrix (range p.n) index p.freq p.shift U + Rect.outer p.correct

lemma margin_lb (p : Plan) (i : ℕ) : 200*(2*10^22) ≤ p.margin i := by
  have ht := p.lower_round i
  rw [S] at ht
  rw [margin,S]
  linarith only [ht]

variable {p : Plan} {U : Field}

lemma discrepancy_bound (hr : p.Ready) (hn : p.n ≤ 200)
    (hb : Compressed p.height p.b U) (hc : Compressed p.height p.c (U*U))
    {i j : ℕ} (hi : i < p.n) (hj : j < p.n) :
    |p.discrepancy U i j| ≤ 2*10^22 := by
  have he : |(p.entry i j:ℝ)| ≤ 10^19 := by exact_mod_cast hr.error hn hi hj
  have ht : |∑ l ∈ range p.n, Rect.weights index l*((scale:ℝ)^2*
      (Rect.B U index l i*Rect.B U index l j) - (comp p.b l i:ℝ)*comp p.b l j)| ≤
      200*(7*10^19) := by
    refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum
      (fun l hl => hb.product hi hj (mem_range.mp hl))).trans ?_)
    rw [sum_const,card_range,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by norm_num)
  have hb' := hb i hi j hj
  have hc' := hc i hi j hj
  unfold discrepancy
  rw [S]
  rw [S] at hb' hc' ht
  rw [abs_le] at he ht hb' hc' ⊢
  constructor <;> linarith only [he.1,he.2,ht.1,ht.2,hb'.1,hb'.2,hc'.1,hc'.2]

lemma gram_real (p : Plan) (i j : ℕ) :
    (p.gramEntry i j:ℝ) =
    (∑ l ∈ range p.n, Rect.weights index l*((comp p.b l i:ℝ)*comp p.b l j)) -
      Rect.gram (range p.n) (fun _ => 1) p.factor i j := by
  rw [gramEntry,Int.cast_sum,Rect.gram,← sum_sub_distrib]
  refine sum_congr rfl fun l _ => ?_
  simp only [factor,Int.cast_sub,Int.cast_mul,weight_eq,Rect.weights,one_mul,mul_assoc]

lemma gram_diff (p : Plan) (U : Field) (i j : ℕ) :
    (∑ l ∈ range p.n, Rect.weights index l*((scale:ℝ)^2*
      (Rect.B U index l i*Rect.B U index l j) - (comp p.b l i:ℝ)*comp p.b l j)) =
      (scale:ℝ)^2*Rect.gram (range p.n) (Rect.weights index) (Rect.B U index) i j -
      ∑ l ∈ range p.n, Rect.weights index l*((comp p.b l i:ℝ)*comp p.b l j) := by
  simp only [mul_sub,sum_sub_distrib,Rect.gram,mul_sum,mul_left_comm _ ((scale:ℝ)^2)]

lemma decompose (p : Plan) (U : Field) :
    (9*(scale:ℝ)^2) • p.target U =
    Rect.diag p.margin + Rect.gram (range p.n) (fun _ => 1) p.factor + p.discrepancy U := by
  ext i j
  simp only [target,Rect.matrix,Rect.outer,Rect.diag,Pi.smul_apply,Pi.add_apply,Pi.sub_apply,
    smul_eq_mul,margin,correct,discrepancy,gram_diff,entry,Int.cast_add,Int.cast_sub,Int.cast_mul,
    Int.cast_ofNat,Int.cast_ite,Int.cast_zero,gram_real]
  rw [S]
  split <;> ring

end Tangential.Spectral.Plan
