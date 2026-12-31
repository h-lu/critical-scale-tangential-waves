module
public import Proofs.Jet.Depth

@[expose] public noncomputable section
namespace Tangential.Wall.Jet
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {δ e : ℝ} {F V : Family}

lemma Full.on_squares (h : Full δ F) (he : 0 < e) (hd : e < δ) :
    ∃ C : ℝ, 0 < C ∧ ∃ k : ℕ, ∀ᶠ t in 𝓝[>] (0:ℝ),
      On e t (fun y z => Uniform (square z 1) (F t y) (C*W z^k)) := by
  obtain ⟨r,hr,hr'⟩ := exists_between hd
  obtain ⟨C,hC,k,hb⟩ := (h.series r (he.trans hr) hr' 0).moderate
  refine ⟨C*2^k,by positivity,k,?_⟩
  filter_upwards [hb,small_one,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (sub_pos.mpr hr))]
    with t ht hp ht' y z hz x hx
  have hx' : ‖x‖ ≤ 1+‖z‖ := by
    have hdist := Layer.Model.dist_square hx
    rw [dist_eq_norm] at hdist
    exact (norm_le_norm_sub_add x z).trans (add_le_add hdist le_rfl)
  have hu : t * ‖x‖ ≤ r := by
    apply (mul_le_mul_of_nonneg_left hx' hp.1.le).trans
    linarith only [hz,show t < r-e from ht']
  have hw : W x ≤ 2*W z := by
    unfold W
    linarith only [hx',norm_nonneg z]
  rw [mul_assoc,← mul_pow]
  exact (ht y x hu).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pos _).le hw k) hC.le)

lemma gradient (hf : Full δ F) (hl : Full δ (L F)) (he : 0 < e) (hd : e < δ) :
    Moderate e (X F) ∧ Moderate e (Y F) := by
  obtain ⟨C,hC,n,hb⟩ := hf.on_squares he hd
  obtain ⟨D,hD,m,hk⟩ := hl.on_squares he hd
  have hi (z : Pt) : 2*(C*W z^n) + D*W z^m + 1 ≤ (2*C+D+1)*W z^(n+m) := by
    rw [add_mul,add_mul,one_mul,← mul_assoc]
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (inc (Nat.le_add_right ..) z)
      (by positivity)) (mul_le_mul_of_nonneg_left (inc (Nat.le_add_left ..) z) hD.le))
      (one_le_pow₀ (one_le z))
  constructor
  · refine ⟨2*C+D+1,by positivity,n+m,?_⟩
    filter_upwards [hb,hk,hf.reg] with t ht kt hs y z hz
    have hw := pos z
    exact (local_dx_bound (c2 (hs y)) (by positivity) (by positivity)
      (ht y z hz) (kt y z hz)).trans (hi z)
  refine ⟨2*C+D+1,by positivity,n+m,?_⟩
  filter_upwards [hb,hk,hf.reg] with t ht kt hs y z hz
  have hw := pos z
  exact (local_dy_bound (c2 (hs y)) (by positivity) (by positivity)
    (ht y z hz) (kt y z hz)).trans (hi z)

end Tangential.Wall.Jet
