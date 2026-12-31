module
public import Proofs.Expansion.Weighted

@[expose] public noncomputable section
namespace Tangential.Wall.Expansion
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

open Jet

variable {δ b : ℝ} {F U : Data}

def EqualsNear (δ : ℝ) (F U : Data) : Prop :=
  ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ p : Pt, h * |p.2| < δ → F h p = U h p

lemma EqualsNear.loc (he : EqualsNear δ F U) : ∀ᶠ h in 𝓝[>] (0:ℝ),
    ∀ p : Pt, h * |p.2| < δ → F h =ᶠ[𝓝 p] U h := by
  filter_upwards [he] with h hh p hp
  have hc : Continuous (fun z : Pt => h * |z.2|) := continuous_const.mul continuous_snd.abs
  filter_upwards [hc.continuousAt (x:=p) (gt_mem_nhds hp)] with z hz
  exact hh z hz

theorem estimate (hf : All δ F) (hd : 0 < δ) (he : EqualsNear δ F U)
    (l i j : ℕ) (hb : 0 < b) :
    Estimate fun C h => ∀ y s : ℝ, |s| ≤ 1 / Real.sqrt h →
      Real.exp (-b * |s|) * |mixed (fun z => U h z -
        ∑ m ∈ Finset.range (l+1), h^m * term F m z) i j (y,s)| ≤ C * h^(l+1) := by
  have hs := hf.rest hd (l+1)
  obtain ⟨C,hC,n,hk⟩ := ((hs (i+j)).mixed (i:=i) (j:=j)).order
  obtain ⟨D,hD,hw⟩ := weight hb n
  refine ⟨C*D,mul_pos hC hD,small_iff.mpr ?_⟩
  filter_upwards [small_one,hk,strip hd,he.loc] with h hp hk ht he y s hs
  have hi := ht s hs
  have hl := he (y,s) hi
  have hL : (fun z => U h z - ∑ m ∈ Finset.range (l+1), h^m * term F m z)
      =ᶠ[𝓝 (y,s)] h^(l+1) • rest F (l+1) h := by
    rw [← remainder_identity hp.1]
    filter_upwards [hl] with p hq
    rw [hq]
  rw [mixed_local hL,mixed_mul,abs_mul,abs_pow,abs_of_pos hp.1]
  have hh := hp.1
  calc
    _ ≤ Real.exp (-b*|s|) * (h^(l+1) * (C*(1+|s|)^n)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hk (y,s) hi.le)
        (by positivity)) (Real.exp_pos _).le
    _ = C * (Real.exp (-b*|s|) * (1+|s|)^n) * h^(l+1) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hw s) hC.le)
      (by positivity)

end Tangential.Wall.Expansion
