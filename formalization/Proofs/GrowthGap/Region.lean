module
public import Proofs.GrowthGap.Threshold

/-! Far from crests the strong fibre bound holds uniformly, with a common cutoff radius for waves and the pulse. -/
@[expose] public noncomputable section
namespace Tangential.GrowthGap
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation GrowingFlux GrowingAxis MovingTest GrowthWeight Transverse LiftGap

variable {c : Cells} {b d : ℝ}

def Far (R T y : ℝ) := ∀ k : ℤ, R ≤ |y - k*T|

lemma amplitude (hc : c.Planar) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ R > 0, ∀ᶠ T in atTop, ∀ W, WaveEnd c T W → ∀ y, Far R T y → W (0,y) ≤ ρ := by
  obtain ⟨C,b,hC,hb,he⟩ := hc.1.end_estimate hc.2.2.2.1
  have hh : Tendsto (fun t => C * exp (-b*t)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,id_eq,mul_zero] using (tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hb))).const_mul C
  obtain ⟨R,hR,h⟩ := ((eventually_gt_atTop (0:ℝ)).and (hh.eventually (ge_mem_nhds hρ))).exists
  have hu (W : Field) (y : ℝ) (hy : R ≤ |y|)
      (hw : |W (0,y)| ≤ C*exp (-b*|y|)) : W (0,y) ≤ ρ :=
    ((le_abs_self _).trans hw).trans ((mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (mul_le_mul_of_nonpos_left hy (neg_nonpos.mpr hb.le))) hC.le).trans h)
  refine ⟨R,hR,?_⟩
  filter_upwards [he,eventually_gt_atTop (0:ℝ)] with T ht hT W hw y hy
  rcases hw with hw|rfl
  · obtain ⟨k,hk,_⟩ := existsUnique_sub_zsmul_mem_Ico hT y (-(T/2))
    rw [zsmul_eq_mul] at hk
    have hm : |y-k*T| ≤ T/2 := abs_le.mpr ⟨hk.1,by linarith [hk.2]⟩
    have ha := congrFun (hw.2.2.1.int_mul k) (0,y-k*T)
    simp only [shift,sub_add_cancel] at ha
    rw [ha]
    exact hu W _ (hy k) (ht W (.inl hw) _ hm)
  obtain ⟨L,hl,hl'⟩ := (he.and (eventually_ge_atTop (2*|y|))).exists
  exact hu c.Q y (by simpa using hy 0) (hl c.Q (.inr rfl) (0,y) (by dsimp; linarith))

theorem region (hc : c.Planar) (hs : Separated c c.upper c.φplus (c.μ^2) b)
    (hd : d < b) :
    ∃ B > 0, ∀ᶠ T in atTop, ∀ X A, WaveEnd c T X → UnitFrame X A →
      ∀ a z, Far B T (c.unitScale*z+a) → Remote c (shift X a) (rescaled c (shift A a)) d z := by
  obtain ⟨ρ,hρ,hh⟩ := threshold hc.1 hs hd
  obtain ⟨B,hB,h⟩ := amplitude hc hρ
  exact ⟨B,hB,h.mono fun T ht X A hw ha x z hz =>
    hh X A (hw.cell hc.2.2.2.1) (hw.even hc.2.2.2.1) ha x z (ht _ hw _ hz)⟩

end Tangential.GrowthGap

