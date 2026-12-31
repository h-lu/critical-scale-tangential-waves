module
public import Proofs.Embedding.Uniform

/-! Real product coordinates for the positive confining operator. -/
@[expose] public noncomputable section
namespace Tangential.Galerkin
open Set Filter MeasureTheory
open scoped ContDiff

abbrev Index := ℕ × ℤ
abbrev H (T : ℝ) := HCell (some T)
abbrev N (T : ℝ) := massNorm (some T)
def K (f : Field) := -dy (dy f)
def A (V : Line) (f : Field) : Field := -lap f + (2:ℝ) • (liftLine V * f)
def E (V : Line) (T : ℝ) (f : Field) := cellQ (some T) (liftLine V) (jet f)

structure Frame (c : Cells) (T : ℝ) where
  lines : c.Lines
  pos : 0 < T
  l : ℕ → ℝ
  e : ℕ → Line
  levels : StrictMono l
  escapes : Tendsto l atTop atTop
  lowest : l 0 = c.μ^2
  ground : e 0 = c.φplus
  mode : ∀ i, LineMode c.upper (l i) (e i)
  unit : ∀ i, (∫ s, e i s ^ 2) = 1
  total : ∀ f : Line, MemLp f 2 → (∀ i, (∫ s, f s * e i s) = 0) → f =ᵐ[volume] 0

variable {c : Cells} {T : ℝ}

lemma frame (hc : c.Lines) (ht : 0 < T) : Nonempty (Frame c T) := by
  obtain ⟨l,e,hl,he,h0,_,hp,_,h,_,h'⟩ := hc.upper_spectrum
  refine ⟨hc,ht,fun i => l (i+1),fun i => e (i+1),?_,he.comp (tendsto_add_atTop_nat 1),
    h0,hp,fun i => (h _ (Nat.succ_pos i)).1,fun i => (h _ (Nat.succ_pos i)).2,?_⟩
  · intro i j hij
    exact hl (Nat.succ_pos i) (Nat.succ_pos j) (by omega)
  intro f hf hq
  apply h' f hf
  rintro (_|i) hi
  · omega
  exact hq i

namespace Frame
variable (b : Frame c T)

def vec (i : Index) : Field := tensor (b.e i.1) (Angle.q T i.2)
def level (i : Index) := bands T b.l i
def angle (_b : Frame c T) (i : Index) := (Angle.freq T i.2)^2

lemma strong (r : Index) : StrongMode (some T) (liftLine c.upper) (b.level r) (b.vec r) :=
  (b.mode r.1).tensor_mode b.lines.isUpper.confines b.lines.1 b.pos r.2

lemma basis : RealBasis (some T) b.vec := by
  refine ⟨fun i => (b.strong i).l2,?_,?_,?_⟩
  · intro r
    unfold vec
    rw [pair_tensor,spanZ,Angle.inner b.pos,ite_eq_left rfl,mul_one]
    simpa only [sq] using b.unit r.1
  · rintro ⟨i,j⟩ ⟨k,u⟩ hne
    simp only [vec,pair_tensor,spanZ,Angle.inner b.pos]
    split
    next hj =>
      have hn : i ≠ k := fun he => hne (Prod.ext he hj)
      rw [(b.mode i).orthogonal (b.mode k) b.lines.isUpper.confines (b.levels.injective.ne hn),zero_mul]
    next => exact mul_zero _
  · intro v hv hv'
    exact tensor_complete b.pos (e := b.e) (fun i => (b.mode i).2.1)
      b.total hv (fun i j => hv' (i,j))

lemma level_eq (i : Index) : b.level i = b.l i.1 + b.angle i := rfl
lemma normal_pos (i : ℕ) : 0 < b.l i := by
  have := b.lines.mu_pos
  exact lt_of_lt_of_le (by rw [b.lowest]; positivity) (b.levels.monotone (Nat.zero_le i))

lemma one_le (i : Index) : 1 ≤ b.level i := by
  have hh := b.lines.unit_coercive (b.strong i).form
  rw [← energy_self,(b.strong i).weak (b.strong i).form,massNorm_sq] at hh
  simp only [jet,b.basis.unit,mul_one] at hh
  linarith only [hh,sq_nonneg (massNorm (some T) (dx (b.vec i))),
    sq_nonneg (massNorm (some T) (dy (b.vec i)))]

lemma finite (R : ℝ) : {i | b.level i ≤ R}.Finite := by
  obtain ⟨n,hn⟩ := eventually_atTop.1 (b.escapes.eventually (eventually_gt_atTop R))
  have ha := finite_bands b.pos (show 0 < |R|+1 by positivity)
  refine ((finite_Iio n).prod ha).subset ?_
  intro i hi
  rw [mem_ofPred_eq,level_eq] at hi
  constructor
  · exact lt_of_not_ge fun h => (hn _ h).not_ge ((le_add_of_nonneg_right (sq_nonneg _)).trans hi)
  change -(|R|+1) + b.angle i ≤ 0
  linarith only [hi,b.normal_pos i.1,le_abs_self R]

lemma op (i : Index) : A c.upper (b.vec i) = b.level i • b.vec i := by
  ext x
  simp only [A,Pi.add_apply,Pi.neg_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul]
  linarith only [(b.strong i).eq x]

lemma angular (i : Index) : K (b.vec i) = b.angle i • b.vec i := by
  ext x
  simp only [K,vec,dy_tensor,Pi.neg_apply,tensor,Angle.dd,Pi.smul_apply,smul_eq_mul,angle]
  ring

end Frame
end Tangential.Galerkin

