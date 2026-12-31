module
public import Proofs.Action.Path

/-! Continuity of the stress at a symmetry axis under pointwise
convergence, including convergence to the zero profile. -/
public noncomputable section
namespace Tangential
open Filter Set MeasureTheory
open scoped Topology ContDiff
variable {V : Line} {F : ℕ → Field} {f : Field} {c : Cells}

namespace IsUpper
variable (hV : IsUpper V) (hF : ∀ n, PositiveCell V (F n))
    (hl : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (f x)))
include hV hF hl

lemma fixed_jet_limit (hf : f = 0 ∨ PositiveCell V f) (j : ℕ) (x : Pt) :
    Tendsto (fun n => (dy^[j] (F n)) x) atTop (𝓝 ((dy^[j] f) x)) := by
  have hs : ContDiff ℝ ∞ f := hf.elim (fun e => e.symm ▸ contDiff_const) (fun h => h.smooth hV)
  induction j generalizing x with
  | zero => exact hl x
  | succ j ih =>
    obtain ⟨B,hB,hb⟩ := hV.tangent_bounds (j+2)
    have h0 : ∀ p, |(dy^[j+2] f) p| ≤ B := by
      rcases hf with rfl|h
      · rw [Function.iterate_fixed dy_zero]
        exact fun _ => by simpa only [Pi.zero_apply,abs_zero] using hB.le
      exact hb _ h
    simp only [Function.iterate_succ_apply'] at h0 hb ⊢
    exact tangent_limit (x:=fun _ => x) (F:=fun n => dy^[j] (F n))
      (c2 (dy_iter_smooth hs j)) h0 hB
      (Eventually.of_forall fun n => ⟨c2 (dy_iter_smooth ((hF n).smooth hV) j),hb _ (hF n)⟩)
      (fun _ => ih _)

lemma normal_product_limit {G : ℕ → Line} {g : Line} {B : ℝ}
    (hG : ∀ n, Continuous (G n)) (hb : ∀ n s, |G n s| ≤ B)
    (hg : ∀ s, Tendsto (fun n => G n s) atTop (𝓝 (g s))) :
    Tendsto (fun n => ∫ s, F n (s,0)*G n s) atTop (𝓝 (∫ s, f (s,0)*g s)) := by
  obtain ⟨A,hA,ha⟩ := hV.amplitude_cap
  obtain ⟨C,hC,hc⟩ := hV.uniform_mixed A 1 hA one_pos 0 0
  have hi := ((exp_abs_int one_pos).const_mul C).mul_const B
  apply tendsto_integral_of_dominated_convergence _ (fun n =>
    (((hF n).1.1.continuous.comp (continuous_id.prodMk continuous_const)).mul
      (hG n)).aestronglyMeasurable) hi _ (Eventually.of_forall fun s => (hl (s,0)).mul (hg s))
  intro n
  filter_upwards with s
  rw [Real.norm_eq_abs,Pi.mul_apply,abs_mul]
  have hh := hc _ (hF n) (fun x _ => ((hF n).2.1.le_sup _).trans (ha _ (hF n))) (s,0)
  rw [mixed_eq] at hh
  exact mul_le_mul hh (hb n s) (abs_nonneg _) (by positivity)

end IsUpper

lemma Cells.Lines.turning_limit (hc : c.Lines) (hF : ∀ n, PositiveCell c.upper (F n))
    (he : ∀ n, EvenZ (F n)) (hf : f = 0 ∨ PositiveCell c.upper f) (he' : EvenZ f)
    (hl : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (f x))) :
    Tendsto (fun n => c.stress (F n) 0) atTop (𝓝 (c.stress f 0)) := by
  have hh {w : Field} (hw : w = 0 ∨ PositiveCell c.upper w) (hev : EvenZ w) :
      c.stress w 0 = (∫ s, w (s,0)*w (s,0)^2)/6 + (∫ s, w (s,0)*dy (dy w) (s,0))/2 := by
    rcases hw with rfl|h
    · simp [stress]
    simpa only [← pow_succ',show 2+1=3 by decide] using!
      h.turning hc.isUpper (hev.dy_zero (h.1.1.differentiable (by decide)))
  simp_rw [hh hf he',fun n => hh (.inr (hF n)) (he n)]
  obtain ⟨B,_,hb⟩ := hc.isUpper.amplitude_cap
  obtain ⟨D,_,hd⟩ := hc.isUpper.tangent_bounds 2
  refine Tendsto.add (Tendsto.div_const ?_ _) (Tendsto.div_const ?_ _)
  · apply hc.isUpper.normal_product_limit hF hl (G:=fun n s => F n (s,0)^2) (B:=B^2)
    · exact fun n => (((hF n).1.1.continuous.comp (continuous_id.prodMk continuous_const))).pow _
    · intro n s
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (((hF n).2.1.le_sup _).trans (hb _ (hF n))) _
    exact fun s => (hl (s,0)).pow _
  apply hc.isUpper.normal_product_limit hF hl (G:=fun n s => dy (dy (F n)) (s,0)) (B:=D)
  · exact fun n => (dy_iter_smooth ((hF n).smooth hc.isUpper) 2).continuous.comp
      (continuous_id.prodMk continuous_const)
  · exact fun n s => hd _ (hF n) (s,0)
  exact fun s => hc.isUpper.fixed_jet_limit hF hl hf 2 (s,0)

end Tangential
