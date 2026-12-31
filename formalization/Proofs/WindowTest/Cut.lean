module
public import Proofs.WindowTest.Jacobi

/-! A product cutoff for the plane Jacobi field. The error is of order inverse length. -/
@[expose] public noncomputable section
namespace Tangential.WindowTest
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Wall TubeMeasure
open scoped RealInnerProductSpace

open Blowup
variable {g : Geometry} {c : Cells} {A : ℝ → Field} {B h a C δ y t k : ℝ}
  {H : Steps} {X : ℕ → Pt} {U : Solutions} {u f φ V W ψ : Field}

open PowerWindow
variable {q : Line} {M T : ℝ}


lemma estimate {x y z s t w L D : ℝ} (hx : |x| ≤ L) (hy : |y| ≤ L)
    (hz : |z| ≤ L + L) (hs : |s| ≤ D) (ht : |t| ≤ D) (hw : |w| ≤ D) :
    |-(z*w) - 2*(x*s+y*t)| ≤ 6*L*D := by
  have hp := (abs_nonneg _).trans hx
  have h₁ := mul_le_mul hx hs (abs_nonneg _) hp
  have h₂ := mul_le_mul hy ht (abs_nonneg _) hp
  have h₃ := mul_le_mul hz hw (abs_nonneg _) (add_nonneg hp hp)
  apply (abs_sub _ _).trans
  rw [abs_neg,abs_mul,abs_mul,abs_of_pos (two_pos : (0:ℝ) < 2)]
  have hb := abs_add_le (x*s) (y*t)
  rw [abs_mul,abs_mul] at hb
  linarith only [hb,h₁,h₂,h₃]

lemma Null.bound (h : Null V f) : ∃ B > 0, ∀ p,
    |f p| ≤ B * exp (-1*|p.1|) ∧ |dx f p| ≤ B * exp (-1*|p.1|) ∧
    |dy f p| ≤ B * exp (-1*|p.1|) := by
  obtain ⟨D,hD,hd⟩ := h.value.2 1 one_pos
  obtain ⟨E,hE,he⟩ := h.first.2 1 one_pos
  obtain ⟨C,hC,hc⟩ := h.second.2 1 one_pos
  refine ⟨D+E+C,by positivity,fun p => ⟨(hd () p).trans ?_,(he () p).trans ?_,
    (hc () p).trans ?_⟩⟩ <;>
    exact mul_le_mul_of_nonneg_right (by linarith only [hD,hE,hC]) (exp_pos _).le

lemma cut_value (hf : Null V f) (hq : Guard 1 T M q) (p : Pt) :
    linear V (tensor q q * f) p =
      -(lap (tensor q q) p * f p) - 2*(dx (tensor q q) p * dx f p + dy (tensor q q) p * dy f p) := by
  have hz : -lap f p + 2*V p*f p = 0 := hf.eq p
  rw [linear,lap_mul (c2 (tensor_test hq.reg hq.reg).1) (c2 hf.reg),Pi.mul_apply]
  linear_combination tensor q q p * hz

lemma error (hf : Null V f) (hM : 0 < M) :
    ∃ D > 0, ∀ T > 0, ∀ q, Guard 1 T M q → ∀ p,
      |linear V (tensor q q * f) p| ≤ D/T * exp (-1*|p.1|) := by
  obtain ⟨B,hB,hb⟩ := hf.bound
  refine ⟨6*M*B,by positivity,fun T hT q hq p => ?_⟩
  have hp : 0 ≤ M/T := by positivity
  have he {a b : ℝ} (ha : |a| ≤ M/T) (hb : |b| ≤ 1) : |a*b| ≤ M/T := by
    rw [abs_mul]
    exact (mul_le_mul ha hb (abs_nonneg _) hp).trans_eq (mul_one _)
  rw [cut_value hf hq,show 6*M*B/T * exp (-1*|p.1|) =
      6*(M/T)*(B * exp (-1*|p.1|)) by ring]
  refine estimate ?_ ?_ ?_ (hb p).2.1 (hb p).2.2 (hb p).1
  · rw [dx_tensor,tensor]
    exact he (hq.first _) (hq.bound _)
  · rw [dy_tensor,tensor,mul_comm]
    exact he (hq.first _) (hq.bound _)
  rw [lap,dx_tensor,dx_tensor,dy_tensor,dy_tensor,Pi.add_apply,tensor,tensor,
    mul_comm (q p.1)]
  exact (abs_add_le _ _).trans (add_le_add (he (hq.second _) (hq.bound _))
    (he (hq.second _) (hq.bound _)))

lemma error_off (hf : Null V f) (hq : Guard 1 T M q) {p : Pt} (hp : p.2 ∉ Icc (-T) T) :
    linear V (tensor q q * f) p = 0 := by
  have he := hq.off p.2 (by simpa [PowerWindow.span] using hp)
  have hx := he.deriv
  have ht := hx.deriv
  rw [cut_value hf hq,lap,dx_tensor,dx_tensor,dy_tensor,dy_tensor,Pi.add_apply]
  simp [tensor,he.eq_of_nhds,hx.eq_of_nhds,ht.eq_of_nhds]

end Tangential.WindowTest
