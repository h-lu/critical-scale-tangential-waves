module
public import Proofs.Crest.Energy
public import Proofs.Crest.Eliminate

/-! Central identities and the three square tests in the unscaled moment variables. -/
@[expose] public noncomputable section
namespace Tangential.Crest
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Moments
namespace Law
variable {c : Cells} {f k : Line} (h : Law c f k)
include h

lemma rec_all (n : ℕ) :
    (2*n+1:ℝ)*m f (n+1) = m (f*f) n - m (c.V*f) n - m k n := by
  have hv := h.lines.V_even
  have he := m_d2 h.fc n
  rw [h.equation,m_add ((hv.mul h.fc).sub (h.fc.mul h.fc)) h.kc,
    m_sub (hv.mul h.fc) (h.fc.mul h.fc)] at he
  linarith only [he]

lemma rec₁ : 3*m f 2 = (2*f 0-1)*m f 1 + f 0/2 - m k 1 := by
  have he := h.rec_all 1
  rw [prod_one h.fc h.fc,prod_one h.lines.V_even h.fc,h.lines.V_m₁,h.lines.V_m₀,m_zero] at he
  norm_num at he
  linarith only [he]

lemma rec₂ : 5*m f 3 = (2*f 0-1)*m f 2 + 2*(m f 1)^2 + m f 1 - m c.V 2*f 0 - m k 2 := by
  have he := h.rec_all 2
  rw [prod_two h.fc h.fc,prod_two h.lines.V_even h.fc,h.lines.V_m₁,h.lines.V_m₀,m_zero] at he
  norm_num at he
  linarith only [he]

lemma rec₃ : 7*m f 4 = (2*f 0-1)*m f 3 + 6*m f 1*m f 2 + 3/2*m f 2 -
    3*m c.V 2*m f 1 - m c.V 3*f 0 - m k 3 := by
  have he := h.rec_all 3
  rw [prod_three h.fc h.fc,prod_three h.lines.V_even h.fc,h.lines.V_m₁,h.lines.V_m₀,m_zero] at he
  norm_num at he
  linarith only [he]

lemma k_test (p : ℝ) : 0 ≤ m k 3-3*p*m k 2+9/4*p^2*m k 1 := by
  have he := h.kcm.shifted_square h.kc 1 (-(3/2)*p)
  change 0 ≤ (-(3/2)*p)^2*m k 1 + 2*1*(-(3/2)*p)*m k 2 + 1^2*m k 3 at he
  linarith only [he]

lemma g_test (p : ℝ) :
    0 ≤ m f 3 - m k 2 - 9/2*p*(m f 2 - m k 1) + 81/16*p^2*(m f 1 - k 0) := by
  have he : 0 ≤ (-(9/4)*p)^2*m (Gamma f-k) 0 + 2*1*(-(9/4)*p)*m (Gamma f-k) 1 +
      1^2*m (Gamma f-k) 2 := h.diff.linear_square (h.fc.gamma.sub h.kc) 1 (-(9/4)*p)
  simp only [m_sub h.fc.gamma h.kc,m_next,Nat.reduceAdd,m_zero k] at he
  linarith only [he]

lemma f_test (p : ℝ) :
    0 ≤ m f 4 - 2*(10/3)*p*m f 3 + ((10/3)^2+2*(13/6))*p^2*m f 2 -
      2*(10/3)*(13/6)*p^3*m f 1 + (13/6)^2*p^4*f 0 := by
  have he : 0 ≤ (13/6*p^2)^2*f 0 + 2*(-(10/3)*p)*(13/6*p^2)*m f 1 +
      ((-(10/3)*p)^2+2*1*(13/6*p^2))*m f 2 + 2*1*(-(10/3)*p)*m f 3 + 1^2*m f 4 :=
    h.fcm.quadratic_square h.fc 1 (-(10/3)*p) (13/6*p^2)
  linarith only [he]

end Law
end Tangential.Crest
