module
public import Proofs.Jet.Weight

@[expose] public noncomputable section
namespace Tangential.Wall.Jet
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {f g : Sheet} {F G : Family} {δ : ℝ}

lemma small_one : ∀ᶠ h in 𝓝[>] (0:ℝ), 0 < h ∧ h ≤ 1 :=
  Eventually.and self_mem_nhdsWithin (eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds zero_lt_one))

lemma inside (hd : 0 < δ) (z : Pt) : ∀ᶠ h in 𝓝[>] (0:ℝ), h * ‖z‖ ≤ δ := by
  have hl : Tendsto (fun h : ℝ => h * ‖z‖) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds).mul_const ‖z‖
  exact hl.eventually (ge_mem_nhds hd)

namespace Moderate
lemma zero : Moderate δ 0 := Nice.zero.moderate δ

lemma congr (hf : Moderate δ F) (he : ∀ᶠ h in 𝓝[>] 0, On δ h (fun y z => F h y z = G h y z)) :
    Moderate δ G := by
  obtain ⟨C,hC,n,hf⟩ := hf
  refine ⟨C,hC,n,?_⟩
  filter_upwards [he,hf] with h he hf y z hz
  exact (congrArg abs (he y z hz)).symm.trans_le (hf y z hz)

lemma add (hf : Moderate δ F) (hg : Moderate δ G) : Moderate δ (F+G) := by
  obtain ⟨C,hC,n,hf⟩ := hf
  obtain ⟨D,hD,m,hg⟩ := hg
  refine ⟨C+D,add_pos hC hD,n+m,?_⟩
  filter_upwards [hf,hg] with h hf hg y z hz
  exact (abs_add_le ..).trans (add_bound hC.le hD.le (hf y z hz) (hg y z hz))

lemma mul (hf : Moderate δ F) (hg : Moderate δ G) : Moderate δ (F*G) := by
  obtain ⟨C,hC,n,hf⟩ := hf
  obtain ⟨D,hD,m,hg⟩ := hg
  refine ⟨C*D,mul_pos hC hD,n+m,?_⟩
  filter_upwards [hf,hg] with h hf hg y z hz
  exact mul_bound (hf _ _ hz) (hg _ _ hz)

lemma neg (hf : Moderate δ F) : Moderate δ (-F) := by
  obtain ⟨C,hC,n,hf⟩ := hf
  refine ⟨C,hC,n,?_⟩
  filter_upwards [hf] with h hf y z hz
  simpa using hf y z hz

lemma of_step (h : Moderate δ (step F f)) (hf : Nice f) : Moderate δ F := by
  obtain ⟨C,hC,n,hb⟩ := h
  obtain ⟨_,D,hD,m,he⟩ := hf
  refine ⟨D+C,add_pos hD hC,m+n,?_⟩
  filter_upwards [hb,small_one] with t hb ht y z hz
  rw [split (F:=F) (f:=f) ht.1]
  refine (abs_add_le ..).trans (add_bound hD.le hC.le (he y z) ?_)
  rw [abs_mul,abs_of_pos ht.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans (hb _ _ hz)

lemma limit (h : Moderate δ (step F f)) (hd : 0 < δ) (y : ℝ) (z : Pt) :
    Tendsto (fun t => F t y z) (𝓝[>] 0) (𝓝 (f y z)) := by
  obtain ⟨C,hC,n,hb⟩ := h
  have ht : Tendsto (fun t : ℝ => t*(C*W z ^ n)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds).mul_const (C*W z ^ n)
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ ht
  filter_upwards [hb,inside hd z,small_one] with t hb hz ht
  have he := hb y z hz
  dsimp only at he
  rw [step_val,abs_div,abs_of_pos ht.1,div_le_iff₀' ht.1] at he
  rwa [Real.dist_eq]

end Moderate

end Tangential.Wall.Jet
