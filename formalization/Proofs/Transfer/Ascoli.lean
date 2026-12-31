module
public import Proofs.Transfer.Trial

/-! Subsequence compactness of the family of physical plane profiles.
A countable dense set suffices under the global first derivative bound. -/
public noncomputable section
namespace Tangential
open Set Filter TopologicalSpace
open scoped Topology
variable {f : Field} {F : ℕ → Field} {B D L : ℝ} {V : Line}

lemma line_dist_le {g h : Line} (hd : ∀ x, HasDerivAt g (h x) x)
    (hb : ∀ x, |h x| ≤ B) (s t : ℝ) : |g s-g t| ≤ B*|s-t| := by
  have aux (s t : ℝ) (ht : t ≤ s) : |g s-g t| ≤ B*|s-t| := by
    rcases ht.eq_or_lt with rfl|ht
    · simp
    obtain ⟨x,_,he⟩ := mv_step (u := g) (v := h) (fun y _ => hd y) ht
    rw [he,abs_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right (hb _) (abs_nonneg _)
  rcases le_total t s with ht|ht
  · exact aux _ _ ht
  rw [abs_sub_comm,abs_sub_comm s t]
  exact aux _ _ ht

lemma gradient_lip (hd : Differentiable ℝ f) (hx : ∀ x, |dx f x| ≤ B)
    (hy : ∀ x, |dy f x| ≤ D) (x y : Pt) : dist (f x) (f y) ≤ (B+D)*dist x y := by
  have h1 := line_dist_le (g := fun s => f (s,x.2)) (h := fun s => dx f (s,x.2))
    (fun s => slice_x hd (s,x.2)) (fun s => hx _) x.1 y.1
  have h2 := line_dist_le (g := fun z => f (y.1,z)) (h := fun z => dy f (y.1,z))
    (fun z => slice_y hd (y.1,z)) (fun z => hy _) x.2 y.2
  rw [Real.dist_eq,add_mul,Prod.dist_eq,Real.dist_eq,Real.dist_eq]
  exact (abs_sub_le _ (f (y.1,x.2)) _).trans (add_le_add
    (h1.trans (mul_le_mul_of_nonneg_left (le_max_left ..) ((abs_nonneg _).trans (hx 0))))
    (h2.trans (mul_le_mul_of_nonneg_left (le_max_right ..) ((abs_nonneg _).trans (hy 0)))))

lemma field_extract (hb : ∀ n x, |F n x| ≤ B) (hL : 0 < L)
    (hd : ∀ n x y, dist (F n x) (F n y) ≤ L*dist x y) :
    ∃ (φ : ℕ → ℕ) (f : Field), StrictMono φ ∧ Continuous f ∧
      ∀ x, Tendsto (fun n => F (φ n) x) atTop (𝓝 (f x)) := by
  let d := denseSeq Pt
  let S := {a : ℕ → ℝ | ∀ i, a i ∈ Icc (-B) B}
  have hc : IsCompact S := isCompact_pi_infinite fun _ => isCompact_Icc
  obtain ⟨g,_,φ,hφ,hg⟩ := hc.tendsto_subseq (x := fun n i => F n (d i))
    (fun n i => abs_le.mp (hb n _))
  have ht (x : Pt) : CauchySeq (fun n => F (φ n) x) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε he
    obtain ⟨i,hi⟩ := (denseRange_denseSeq Pt).exists_dist_lt x (show 0 < ε/3/L by positivity)
    have h0 : L*dist x (d i) < ε/3 := by rw [mul_comm]; exact (lt_div_iff₀ hL).mp hi
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp (tendsto_pi_nhds.mp hg i).cauchySeq (ε/3)
      (by positivity)
    refine ⟨N,fun m hm n hn => ?_⟩
    have h1 := (hd (φ m) x (d i)).trans_lt h0
    have h2 := (hd (φ n) x (d i)).trans_lt h0
    rw [dist_comm] at h2
    exact (dist_triangle4 _ (F (φ m) (d i)) (F (φ n) (d i)) _).trans_lt (by
      have hh : dist (F (φ m) (d i)) (F (φ n) (d i)) < ε/3 := hN m hm n hn
      linarith)
  choose f hf using fun x => cauchySeq_tendsto_of_complete (ht x)
  refine ⟨φ,f,hφ,?_,hf⟩
  apply LipschitzWith.continuous (K := ⟨L,hL.le⟩)
  exact lipschitzWith_iff_dist_le_mul.mpr fun x y =>
    le_of_tendsto ((hf x).dist (hf y)) (Eventually.of_forall fun n => hd (φ n) x y)

lemma IsUpper.extract (hV : IsUpper V) (hw : ∀ n, PositiveCell V (F n)) :
    ∃ (φ : ℕ → ℕ) (f : Field), StrictMono φ ∧ Continuous f ∧
      ∀ x, Tendsto (fun n => F (φ n) x) atTop (𝓝 (f x)) := by
  obtain ⟨C,hC,hc⟩ := hV.amplitude_cap
  have hb (n : ℕ) : Uniform univ (F n) C := fun x _ =>
    ((hw n).2.1.le_sup x).trans (hc _ (hw n))
  obtain ⟨A,hA,ha⟩ := hV.uniform_mixed C 1 hC one_pos 1 0
  obtain ⟨B,hB,hd⟩ := hV.uniform_mixed C 1 hC one_pos 0 1
  refine field_extract (fun n x => hb n x trivial) (add_pos hA hB)
    (fun n => gradient_lip ((hw n).1.1.differentiable (by decide)) ?_ ?_)
  · intro x
    have he := (ha _ (hw n) (hb n) x).trans (mul_le_of_le_one_right hA.le
      (Real.exp_le_one_iff.mpr (by simp)))
    simpa [mixed,dx] using he
  intro x
  have he := (hd _ (hw n) (hb n) x).trans (mul_le_of_le_one_right hB.le
    (Real.exp_le_one_iff.mpr (by simp)))
  simpa [mixed,dy] using he

end Tangential

