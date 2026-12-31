module
public import Proofs.PhaseSeries.Sum

/-! Exact division of the germ at zero by powers of the small parameter. -/
@[expose] public noncomputable section
namespace Tangential.PhaseSeries
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U : Set E} {f : E → ℝ} {x : E} {ζ : Line}
  {i j k m n : ℕ} {δ a C r R : ℝ}

variable {F : ℕ → E → ℝ} {ε : ℕ → ℝ}

namespace Suitable

variable (h : Suitable ζ ε F U)
include h

lemma tends : Tendsto ε atTop (𝓝 0) :=
  squeeze_zero (fun n => (h.pos n).le) h.small budget_sum.tendsto_atTop_zero

lemma outside (ht : ε i ≤ |a|) (m : ℕ) (x : E) : term ζ ε F m i (a,x) = 0 := by
  have hi := h.pos i
  have hz := vanishes h.cutoff (a:=a/ε i) (by
    rw [abs_div,abs_of_pos hi,one_le_div hi]; exact ht)
  unfold term
  split
  · simp [atom,hz]
  rfl

lemma finite (m : ℕ) (a : ℝ) :
    ∃ N, ∀ i ≥ N, ∀ x : E, term ζ ε F m i (a,x) = 0 := by
  rcases eq_or_ne a 0 with rfl|ha
  · refine ⟨m+1,fun i hi x => ?_⟩
    rw [term,ite_eq_left (by omega : m ≤ i)]
    simp [atom,zero_pow (by omega : i-m ≠ 0)]
  exact eventually_atTop.mp ((h.tends.eventually (ge_mem_nhds
    (abs_pos.mpr ha))).mono fun i hi x => h.outside hi m x)

lemma summable (m : ℕ) (a : ℝ) (x : E) :
    Summable (fun i => term ζ ε F m i (a,x)) := by
  obtain ⟨N,hN⟩ := h.finite m a
  exact summable_of_ne_finset_zero (s:=Finset.range N) fun i hi =>
    hN i (le_of_not_gt (by simpa using hi)) x

lemma peel (m : ℕ) :
    ∀ᶠ a in 𝓝 (0:ℝ), ∀ x, tail ζ ε F m (a,x) =
      F m x + a * tail ζ ε F (m+1) (a,x) := by
  have ht : ContinuousAt (fun a : ℝ => |a / ε m|) 0 := by fun_prop
  filter_upwards [ht.eventually (ge_mem_nhds (a:=(1/2:ℝ)) (by norm_num))] with a ha x
  rw [← sub_eq_iff_eq_add,tail,tail,← tsum_mul_left,
    ← (h.summable m a x).tsum_sub ((h.summable (m+1) a x).mul_left a),tsum_eq_single m]
  · simp [term,atom,h.cutoff.2.1 _ ha]
  intro i hi
  rcases hi.lt_or_gt with hi|hi
  · simp only [term,ite_eq_right (by omega : ¬ m ≤ i),ite_eq_right (by omega : ¬ m+1 ≤ i),
      Pi.zero_apply,mul_zero,sub_zero]
  rw [term,term,ite_eq_left hi.le,ite_eq_left (show m+1 ≤ i from hi),atom,atom,show i-m=i-(m+1)+1 by omega,pow_succ]
  ring

lemma center (m : ℕ) (x : E) : tail ζ ε F m (0,x) = F m x := by
  simpa using (h.peel m).self_of_nhds x

lemma expansion (m : ℕ) : ∀ᶠ a in 𝓝 (0:ℝ), ∀ x, tail ζ ε F 0 (a,x) =
    (∑ i ∈ Finset.range m, a^i * F i x) + a^m * tail ζ ε F m (a,x) := by
  induction m with
  | zero => simp
  | succ m ih =>
    filter_upwards [ih,h.peel m] with a ha he x
    rw [ha x,he x,Finset.sum_range_succ,pow_succ]
    ring

end Suitable

end Tangential.PhaseSeries
