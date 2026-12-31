module
public import Proofs.Repeat.Half

/-! Partition the lifted cylinder into its successive half-periods.
The test functions are still defined on the whole covering plane. -/
@[expose] public noncomputable section
namespace Tangential.Repeat
open Set Filter MeasureTheory Galerkin
variable {L T : ℝ} {W f : Field} {d : ℕ} {c : Cells}

def block (L : ℝ) (i : ℕ) := belt (i*(L/2)) (i*(L/2)+L/2)
def test (L : ℝ) (W : Field) (i : ℕ) := (block L i).indicator (W*W)

lemma block_subset (hl : 0 < L) (ht : T = d*(L/2)) (i : Fin d) :
    block L i ⊆ belt 0 T := by
  intro x hx
  refine ⟨lt_of_le_of_lt (by positivity) hx.1,hx.2.trans ?_⟩
  rw [ht]
  have h : (i.val:ℝ)+1 ≤ d := by exact_mod_cast i.isLt
  nlinarith only [mul_le_mul_of_nonneg_right h (half_pos hl).le]

lemma partition (hl : 0 < L) (ht : T = d*(L/2)) (hi : IntegrableOn f (slab T)) :
    (∫ x in slab T, f x) = ∑ i : Fin d, ∫ x in block L i, f x := by
  subst T
  rw [IntegrableOn,← belt_open] at hi
  rw [← belt_open,← Finset.sum_range (f:=fun i => ∫ x in block L i, f x)]
  induction d with
  | zero => simp [belt]
  | succ d ih =>
    rw [Nat.cast_succ,add_mul,one_mul,← belt_union (by positivity : 0 ≤ (d:ℝ)*(L/2))
      (le_add_of_nonneg_right (half_pos hl).le)] at hi ⊢
    have hj := integrableOn_union.mp hi
    rw [setIntegral_union (belt_disjoint ..) (belt_meas ..) hj.1 hj.2,
      ih hj.1,Finset.sum_range_succ]
    rfl

lemma test_l2 (hw : Core T W) (L : ℝ) (i : ℕ) : L2Cell (some T) (test L W i) :=
  (hw.mul hw).l2.indicator (belt_meas ..).nullMeasurableSet

lemma test_pair (hl : 0 < L) (ht : T = d*(L/2)) (i : Fin d) :
    pair (some T) f (test L W i) = ∫ x in block L i, f x * (W*W) x := by
  rw [pair,region,← belt_open,test]
  simp only [← Set.indicator_mul_right]
  have hm : MeasurableSet (block L i) := belt_meas ..
  rw [integral_indicator hm,Measure.restrict_restrict hm,
    inter_eq_self_of_subset_left (block_subset hl ht i)]

lemma block_int (f : Field) (L : ℝ) (i : ℕ) :
    (∫ x in block L i, f x) = ∫ x in slab (L/2), shift f (i*(L/2)) x := by
  have he := belt_integral f (i*(L/2)) (i*(L/2)+L/2) (i*(L/2))
  rw [sub_self,add_sub_cancel_left,belt_open] at he
  exact he.symm

lemma even_shift (he : EvenZ W) (hp : Period W L) (i : ℕ) :
    EvenZ (shift W (i*(L/2))) := by
  induction i with
  | zero => simpa using he
  | succ i ih =>
    rw [Nat.cast_succ,add_mul,one_mul,add_comm,shift_add]
    exact ih.shift_half (hp.shift _)

lemma block_bound (hc : c.Lines) (hw : Variational c.upper L W) (he : EvenZ W)
    (hf : Core T f) (ht : T = d*(L/2)) (i : Fin d) :
    0 ≤ cubic L W * (∫ x in block L i, density (c.U W) (jet f) x) +
      2 * pair (some T) f (test L W i) ^ 2 := by
  let a := (i.val:ℝ)*(L/2)
  have hm := half_bound hc (hw.rotate hc a) (even_shift he hw.allowed.2 i) (hf.rotate a)
  obtain ⟨hW,hW'⟩ := hw.norms hc
  rw [cubic_rotate hw.allowed hW hW' a,jet,dx_shift,dy_shift hf.diff] at hm
  rw [test_pair hw.allowed.1 ht i,block_int,block_int]
  exact hm

lemma core_bound (hc : c.Lines) (hw : Variational c.upper L W) (he : EvenZ W)
    (hf : Core T f) (ht : T = d*(L/2)) (ht' : 0 < T) :
    0 ≤ cubic L W * cellQ (some T) (c.U W) (jet f) +
      2 * ∑ i : Fin d, pair (some T) f (test L W i) ^ 2 := by
  have hi := (hf.form ht').int_density ((hc.matched_iff W).mpr (.inr hw.cell))
  rw [q_eq,region,partition hw.allowed.1 ht hi,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_nonneg (fun i _ => block_bound hc hw he hf ht i)

end Tangential.Repeat
