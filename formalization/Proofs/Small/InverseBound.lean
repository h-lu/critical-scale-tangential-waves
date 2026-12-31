module
public import Proofs.Small.Rows

/-! Restoring the graph norm after testing against the two
solution components and the distinguished cosine. -/
public noncomputable section
namespace Tangential.Small
open Galerkin Certificate.Chart
variable {c : Cells} {b : Frame c tau} {t : ℝ} {x : Triple}

lemma graph_row (b : Frame c tau) (ht : t ∈ seg) (u : Space) :
    ‖u‖ ≤ ‖curP b t u‖ + 68/10*‖b.R u‖ := by
  have hl : 1 ≤ chart.freq t := by linarith only [(freq_range ht).1]
  have he := norm_le_norm_sub_add (mainOp b (chart.freq t) u) ((2:ℝ) • b.prod (X b t) u)
  rw [← P_apply,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2)] at he
  linarith only [main_bound b hl u,he,X_prod b ht u]

private lemma rows {U V Z m : ℝ} (hm : 0 ≤ m)
    (h₁ : 24/10*U ≤ m + 73/100*V + 28/100*Z)
    (h₂ : 55/10*V ≤ m + 362/100*U + 5/100*Z)
    (h₃ : 345/100*Z ≤ m + 362/100*U + 4/10*V) :
    U ≤ m ∧ V ≤ m ∧ Z ≤ 16/10*m := by
  refine ⟨?_,?_,?_⟩ <;> linarith

lemma inverse_bound (ht : t ∈ seg) (hx : x ∈ good b) (ho : (linear b t x).2.2 = 0) :
    ‖x‖ ≤ 20 * ‖linear b t x‖ := by
  let m := ‖linear b t x‖
  have hm : 0 ≤ m := norm_nonneg _
  have ha : ‖lin₁ b t x‖ ≤ m := (tri_norm (linear b t x)).1
  have hb : ‖lin₂ b t x‖ ≤ m := (tri_norm (linear b t x)).2.1
  have he := even_P b ht (x:=x.1) (mem_good.mp hx).1
  have h₁ := row₁ b ht x
  have h₂ := row₂ b ht x
  obtain ⟨hu,hv,hz⟩ := rows (U:=‖b.R x.1‖) (V:=‖b.R x.2.1‖) (Z:=|x.2.2|) hm
    (by linarith only [he,h₁,ha]) (by linarith only [second_test ht hx ho,hb])
    (by linarith only [scalar_test b ht x,hb])
  refine tri_le.mpr ⟨?_,?_,by linarith only [hm,hz]⟩
  · linarith only [graph_row b ht x.1,h₁,ha,hu,hv,hz,hm]
  have hl : ‖curP b t x.2.1‖ ≤ ‖curP b t x.2.1+x.2.2 • b.R (G b)‖ + |x.2.2| * ‖b.R (G b)‖ := by
    simpa only [add_sub_cancel_right,norm_smul,Real.norm_eq_abs] using
      norm_sub_le (curP b t x.2.1+x.2.2 • b.R (G b)) (x.2.2 • b.R (G b))
  have hg : ‖b.R (G b)‖ ≤ 37/10 := by rw [← KG]; exact angY b start
  linarith only [graph_row b ht x.2.1,h₂,hb,hu,hv,hz,hm,hl,
    mul_le_mul_of_nonneg_left hg (abs_nonneg x.2.2)]

lemma lin_inj (ht : t ∈ seg) (hx : x ∈ good b) (h : linear b t x = 0) : x = 0 := by
  have hh := inverse_bound ht hx (by rw [h]; rfl)
  rw [h,norm_zero,mul_zero,norm_le_zero_iff] at hh
  exact hh

end Tangential.Small
