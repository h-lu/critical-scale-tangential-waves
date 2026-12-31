module
public import Proofs.Layer.Bounds

@[expose] public noncomputable section
namespace Tangential.Wall.Layer
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

namespace Model
variable {ι : Type*} {b : Model ι} {F G : ι → Field} {n : ℕ}

lemma Agree.local_eq (a : b.Agree F G) (i : ι) {x : Pt} (hx : b.h i • x ∈ b.O) :
    F i =ᶠ[𝓝 x] G i := by
  filter_upwards [((continuous_const (y:=b.h i)).smul continuous_id : Continuous (fun y : Pt => b.h i • y))
    |>.continuousAt (x:=x) (b.opened.mem_nhds hx)] with y hy using a i y hy

lemma Agree.x (a : b.Agree F G) : b.Agree (fun i => dx (F i)) (fun i => dx (G i)) :=
  fun i _ hx => local_dx (a.local_eq i hx)

lemma Agree.y (a : b.Agree F G) : b.Agree (fun i => dy (F i)) (fun i => dy (G i)) :=
  fun i _ hx => local_dy (a.local_eq i hx)

lemma Agree.growth (a : b.Agree F G) (h : b.Growth G) : b.Growth F := by
  intro K hs hc
  obtain ⟨M,hM,h⟩ := h K hs hc
  exact ⟨M,hM,h.map (fun i x hx ht => by rwa [a i x (hs hx)])⟩

lemma Agree.higher (a : b.Agree F G) (hf : ∀ i, ContDiff ℝ ∞ (F i))
    (h : Rates.Higher b.Growth n G) : Rates.Higher b.Growth n F := by
  induction n generalizing F G with
  | zero => exact ⟨hf,a.growth h.2⟩
  | succ n ih =>
    exact ⟨ih a hf h.1,ih a.x (fun i => dx_smooth (hf i)) h.2.1,
      ih a.y (fun i => dy_smooth (hf i)) h.2.2⟩

lemma pad (b : Model ι) {K : Set Pt} (hs : K ⊆ b.O) (hc : IsCompact K) :
    ∃ D ⊆ b.O, IsCompact D ∧
      b.Holds K (fun i x => ∀ y ∈ square x 1, b.h i • y ∈ D) := by
  obtain ⟨r,hr,ht⟩ := hc.exists_cthickening_subset_open b.opened hs
  refine ⟨Metric.cthickening r K,ht,hc.cthickening,?_⟩
  unfold Holds
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)] with t h i hi x hx y hy
  apply Metric.mem_cthickening_of_dist_le _ _ _ _ hx
  rw [dist_smul₀,Real.norm_eq_abs,abs_of_pos (b.pos _)]
  exact (mul_le_of_le_one_right (b.pos _).le (dist_square hy)).trans (hi.trans_le (le_of_lt h))

lemma local_pair (h : b.Growth F) (k : b.Growth G) {K : Set Pt} (hs : K ⊆ b.O)
    (hc : IsCompact K) :
    ∃ L M : ℝ, 0 < L ∧ 0 < M ∧ b.Holds K (fun i x => ∀ y ∈ square x 1,
      b.h i • y ∈ b.O ∧ b.W i x - L ≤ b.W i y ∧
      |F i y| ≤ M * b.W i x ∧ |G i y| ≤ M * b.W i x) := by
  obtain ⟨D,hs',hc',hd⟩ := b.pad hs hc
  obtain ⟨M,hM,hm⟩ := h _ hs' hc'
  obtain ⟨N,hN,hn⟩ := k _ hs' hc'
  obtain ⟨L,hL,hl⟩ := b.weight_control
  refine ⟨L,(M+N)*L,hL,by positivity,?_⟩
  unfold Holds at *
  filter_upwards [hd,hm,hn] with t hd hm hn i hi x hx y hy
  have he := hd i hi x hx y hy
  have hu := hl i x y hy
  refine ⟨hs' he,hu.1,?_,?_⟩
  · rw [mul_assoc]
    exact (hm i hi y he).trans (mul_le_mul (le_add_of_nonneg_right hN.le) hu.2
      (b.wpos ..).le (add_pos hM hN).le)
  rw [mul_assoc]
  exact (hn i hi y he).trans (mul_le_mul (le_add_of_nonneg_left hM.le) hu.2
    (b.wpos ..).le (add_pos hM hN).le)

end Model

end Tangential.Wall.Layer
