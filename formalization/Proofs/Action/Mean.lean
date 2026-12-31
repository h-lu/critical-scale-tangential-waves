module
public import Proofs.Action.Chain

/-! Evaluating the conserved stress by averaging over a physical
period. The weak equation eliminates the normal energy. -/
public noncomputable section
namespace Tangential
open Galerkin Set MeasureTheory Filter
variable {c : Cells} {W : Field} {T L r : ℝ}

lemma PositiveCell.square (h : PositiveCell c.upper W) : A c.upper W = W*W := by
  ext p
  simp only [A,Pi.add_apply,Pi.neg_apply,Pi.smul_apply,Pi.mul_apply,smul_eq_mul,liftLine]
  linarith only [h.1.2 p]

lemma Cells.Lines.stress_integral (hc : c.Lines) (h : PositiveCell c.upper W) (ht : 0 < T) :
    ∫ x in region (some T), stressDensity c.upper W x = T*c.stress W 0 := by
  have hi := ((h.density_decay hc.isUpper).on_slab T).integrable
  unfold IntegrableOn at hi
  rw [measure_region] at hi ⊢
  rw [integral_prod_symm _ hi]
  have he (z : ℝ) : (∫ s, stressDensity c.upper W (s,z)) = c.stress W 0 :=
    hc.stress_constant W h z
  simp_rw [he]
  rw [setIntegral_const,spanZ,Real.volume_real_Ioo_of_le ht.le,sub_zero,smul_eq_mul]

lemma Cells.Lines.stress_mean (hc : c.Lines) (h : PositiveCell c.upper W)
    (ht : 0 < T) (hp : Period W T) :
    T*c.stress W 0 = pair (some T) W (W*W)/6 - pair (some T) (dy W) (dy W) := by
  have hw := h.core hc.isUpper hp
  have hv := hw.form ht
  have hu : Matched (liftLine c.upper) := by
    simpa only [U,sub_zero] using (hc.matched_iff 0).mpr (Or.inl rfl)
  have he : energy (some T) (liftLine c.upper) (jet W) (jet W) = pair (some T) W (W*W) := by
    rw [(hw.strong ht hc.isUpper).weak hv,h.square]
    rfl
  have hq := hv.qpair hv hu
  have h1 := hw.l2.integrable_mul (hw.mul hw).l2
  have h2 := hw.second.l2.integrable_mul hw.second.l2
  have hh (x : Pt) : stressDensity c.upper W x =
      cross (liftLine c.upper) (jet W) (jet W) x/2 - W x * (W*W) x/3 - dy W x*dy W x := by
    simp only [stressDensity,cross,jet,liftLine,Pi.mul_apply]
    ring
  rw [← hc.stress_integral h ht]
  simp_rw [hh]
  unfold IntegrableOn at hq
  erw [integral_sub ((hq.div_const 2).sub (h1.div_const 3)) h2,
    integral_sub (hq.div_const 2) (h1.div_const 3),integral_div,integral_div]
  unfold energy pair at he
  unfold pair
  simp only [Pi.mul_apply] at he ⊢
  linarith only [he]

lemma Cells.Lines.scaled_mean (hc : c.Lines) (hr : 0 < r) (he : r*L = T) (ht : 0 < L)
    (hw : Core T W) (h : PositiveCell c.upper (stretch r W)) :
    T*c.stress (stretch r W) 0 = pair (some T) W (W*W)/6 - r^2*pair (some T) (dy W) (dy W) := by
  have hh := hc.stress_mean h ht (hw.period.stretch he)
  rw [show stretch r W * stretch r W = stretch r (W*W) from rfl,
    pair_stretch hw.l2 (hw.mul hw).l2 hr he,dy_stretch,pair_smul,pair_smul_right,
    pair_stretch hw.second.l2 hw.second.l2 hr he] at hh
  nth_rw 1 [← he]
  rw [mul_assoc,hh]
  field_simp

end Tangential
