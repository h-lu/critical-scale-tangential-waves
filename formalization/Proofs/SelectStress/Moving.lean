module
public import Proofs.SelectStress.Compact

/-! All local dilation corrections have the same limit at every moving center and on every further subsequence. -/
@[expose] public noncomputable section
namespace Tangential.SelectStress
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild Tangential.Geometry CapField

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {u v f M V : Field} {i j : ℕ} {C B β R : ℝ}

variable {L Y : Steps} {U : Solutions} {φ : ℕ → ℕ} {H S : Line} {W : Field}

lemma small_change (d : Built g c A I₀) (hl : g.Localization c A) (hb : 0 < B) (β : ℝ) :
    ∃ C ≥ 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ f, Bounded g A B h f →
      ∀ y, |read d β h f y - read d 0 h f y| ≤ C * h := by
  obtain ⟨C,hC,hc⟩ := total_bound (decay d hl hb β).2.2
  refine ⟨C*|β|,by positivity,?_⟩
  filter_upwards [hc,d.valid,upper_sol d] with h he hh ha f hf y
  have hv := applies hh ha hf β y
  have hz := applies hh ha hf 0 y
  rw [read,read,← hv.1.sum_sub hz.1]
  simp only [sheet,stressAt,mul_zero,zero_smul,add_zero,add_sub_cancel_left,sum_smul,
    abs_mul,abs_of_pos hh.1]
  rw [mul_comm _ h,mul_comm C,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (he _ hf _) (abs_nonneg _)) hh.1.le

namespace Chosen
variable (w : Chosen d B L U S)
include w

lemma subseq (hφ : StrictMono φ) : Chosen d B (L ∘ φ) (U ∘ φ) S :=
  ⟨w.loc,w.pos,restrict w.seq hφ,w.cont,w.periodic,fun y => (w.limit y).comp hφ.tendsto_atTop⟩

lemma to_zero : Tendsto L atTop (𝓝 0) := w.seq.1.mono_right nhdsWithin_le_nhds

lemma moving (β : ℝ) (hy : Tendsto Y atTop (𝓝 y)) :
    Tendsto (fun n => read d β (L n) (data A L U n) (Y n)) atTop (𝓝 (S y)) := by
  obtain ⟨C,hC,hc⟩ := small_change d w.loc w.pos β
  obtain ⟨_,K,_,hK,hk⟩ := bounds d w.loc w.pos 0
  have ht : Tendsto (fun n => C * L n + K * |Y n - y|) atTop (𝓝 0) := by
    simpa using (w.to_zero.const_mul C).add ((hy.sub_const y).abs.const_mul K)
  have hh : Tendsto (fun n => dist (read d β (L n) (data A L U n) (Y n))
      (read d 0 (L n) (data A L U n) y)) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ ht
    filter_upwards [w.seq.1.eventually hc,w.seq.1.eventually hk,bound_data w.seq] with n he hv hf
    rw [Real.dist_eq]
    exact (abs_sub_le _ (read d 0 (L n) (data A L U n) (Y n)) _).trans
      (add_le_add (he _ hf _) ((hv _ hf).2.2 _ _))
  have hi := hh.add (tendsto_iff_dist_tendsto_zero.mp (w.limit y))
  rw [add_zero] at hi
  exact tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg) (fun _ => dist_triangle ..) hi)

end Chosen

end Tangential.SelectStress
