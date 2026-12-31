module
public import Proofs.CylReturn.Loop

/-! The two bounds remain uniform on both sides of the transition at I = h. -/
@[expose] public noncomputable section
namespace Tangential.CylReturn
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild CylStrip CylPath CylColumns CylSize

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {M V f u : Field} {p q k : Line} {B C D T l e : ℝ} {v : Pt}


variable {L U : ℝ} {X Y : Line → ℝ}

lemma gap_pos (hh : 0 < h) (hi : 0 < I) : 0 < gapScale h I := by
  unfold gapScale
  positivity

lemma scales (hh : 0 < h) (hi : 0 < I) (hl : 0 < L) :
    gapScale h I ≤ I ∧ (L/h)*gapScale h I ≤ L ∧ I*(L/h)^2*gapScale h I ≤ L^2 := by
  have hu := div_pos hi hh
  have hp : 0 < 1+I/h := by positivity
  rw [gapScale]
  refine ⟨div_le_self hi.le (one_le_pow₀ (by linarith)),?_,?_⟩
  · rw [← mul_div_assoc,div_mul_eq_mul_div,mul_div_assoc,div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (by nlinarith only [hu,sq_nonneg (I/h)]) hl.le
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  have he : I*(L/h)^2*I = L^2*(I/h)^2 := by ring
  rw [he]
  exact mul_le_mul_of_nonneg_left (by nlinarith only [hu]) (sq_nonneg _)

lemma scale_lower (hh : h ∈ Ioc (0:ℝ) 1) (hi : I ∈ Icc (h^P) I₀) :
    h^(P+2)/(1+I₀)^2 ≤ gapScale h I := by
  have hp := Real.rpow_pos_of_pos hh.1 P
  have hos := hp.trans_le hi.1
  have ho := hos.trans_le hi.2
  rw [Real.rpow_add hh.1,Real.rpow_two,gapScale,show I/(1+I/h)^2 = I*h^2/(h+I)^2 by
    have := hh.1; field_simp]
  exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hi.1 (sq_nonneg _))
    (by have := hh.1; positivity) (pow_le_pow_left₀ (by linarith [hh.1]) (add_le_add hh.2 hi.2) _)

lemma Loop.uniform (H : Loop (L/h) k D X Y) (hh : 0 < h) (hi : 0 < I) (hl : 0 < L)
    (ha : 0 < a) (hb : 0 < B) (hc : 0 < C) (he : 0 ≤ e)
    (ht : size (L/h) k ∈ Icc (a*I*(L/h)) (B*I*(L/h)))
    (hd : D ≤ C*e*(L/h)*gapScale h I) (hq : Cycle (L/h) q) :
    |X q| ≤ (2*C*L+C/a)*e*size (L/h) q ∧
    |Y q| ≤ (4*C*L+4*C*B*L^2)*e*size (L/h) q := by
  obtain ⟨h0,h1,h2⟩ := scales hh hi hl
  have hg := gap_pos hh hi
  have hd' : D ≤ C*e*L := hd.trans (by rw [mul_assoc];exact mul_le_mul_of_nonneg_left h1 (by positivity))
  have hx : D/size (L/h) k ≤ C*e/a := by
    rw [div_le_div_iff₀ H.size_pos ha]
    calc
      _ ≤ C*e*(L/h)*I*a := mul_le_mul_of_nonneg_right
        (hd.trans (mul_le_mul_of_nonneg_left h0 (by positivity))) ha.le
      _ = C*e*(a*I*(L/h)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ht.1 (by positivity)
  have hy : D*size (L/h) k ≤ C*e*B*L^2 := by
    refine (mul_le_mul hd ht.2 H.size_pos.le (by positivity)).trans ?_
    convert mul_le_mul_of_nonneg_left h2 (show 0 ≤ C*e*B by positivity) using 1
    ring
  exact ⟨(H.x_bound hq).trans (mul_le_mul_of_nonneg_right (by rw [show C*e/a=C/a*e by ring] at hx; linarith only [hd',hx])
    (size_nonneg ..)),(H.y_bound hq).trans (mul_le_mul_of_nonneg_right
      (by linarith only [hd',hy]) (size_nonneg ..))⟩

end Tangential.CylReturn
