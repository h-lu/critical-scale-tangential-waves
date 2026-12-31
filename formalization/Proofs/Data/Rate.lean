module
public import Proofs.Mixture.Scaling

/-! Exponential growth in the tangent variable and all exponential decay
rates in the normal variable. The weight in this definition is never
differentiated. Local elliptic estimates use its value at a fixed centre. -/
@[expose] public noncomputable section
namespace Tangential.Rates
open Set
open scoped ContDiff
variable {ι : Type*} {F G : ι → Field} {ν r : ℝ}

def scaleAt (r ν : ℝ) (p : Pt) := Real.exp (-(r*|p.1|+ν*|p.2|))
def TangentialBound (r ν : ℝ) (F : ι → Field) :=
  ∃ C : ℝ, 0 < C ∧ ∀ i x, |F i x| ≤ C * Real.exp (r*|x.1|+ν*|x.2|)
def Tilted (ν : ℝ) (F : ι → Field) :=
  ∀ b, 0 < b → TangentialBound (-b) ν F

namespace TangentialBound
lemma localize (h : TangentialBound r ν F) : ∃ C, 0 < C ∧ ∀ i p,
    Uniform (square p 1) (scaleAt r ν p • F i) C := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C * Real.exp (|r|+|ν|),by positivity,fun i p y hy => ?_⟩
  have hh (a b t : ℝ) (he : |a-b| ≤ 1) : t*|a| - t*|b| ≤ |t| := by
    have hz := mul_le_mul_of_nonneg_left ((abs_abs_sub_abs_le _ _).trans he) (abs_nonneg t)
    rw [← abs_mul,mul_one,mul_sub] at hz
    exact (abs_le.mp hz).2
  rw [Pi.smul_apply,smul_eq_mul,abs_mul,scaleAt,abs_of_pos (Real.exp_pos _)]
  refine (mul_le_mul_of_nonneg_left (h i y) (Real.exp_pos _).le).trans ?_
  rw [mul_left_comm,← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
    linarith only [hh _ _ r hy.1,hh _ _ ν hy.2])) hC.le

lemma recover {C : ℝ} (hC : 0 < C)
    (h : ∀ i p, |scaleAt r ν p*F i p| ≤ C) : TangentialBound r ν F := by
  refine ⟨C,hC,fun i p => ?_⟩
  have hl := h i p
  rw [scaleAt,abs_mul,abs_of_pos (Real.exp_pos _),Real.exp_neg,
    inv_mul_le_iff₀ (Real.exp_pos _)] at hl
  exact hl.trans_eq (mul_comm _ _)

lemma gradient (h : TangentialBound r ν F) (hl : TangentialBound r ν (fun i => lap (F i)))
    (hc : ∀ i, ContDiff ℝ ∞ (F i)) :
    TangentialBound r ν (fun i => dx (F i)) ∧ TangentialBound r ν (fun i => dy (F i)) := by
  obtain ⟨M,hM,hm⟩ := h.localize
  obtain ⟨K,hK,hk⟩ := hl.localize
  have aux (i : ι) (p : Pt) :
      |scaleAt r ν p * dx (F i) p| ≤ 2*M+K+1 ∧
      |scaleAt r ν p * dy (F i) p| ≤ 2*M+K+1 := by
    let a := scaleAt r ν p
    have hd : ContDiff ℝ 2 (a • F i) := (c2 (hc i)).const_smul a
    have he : Uniform (square p 1) (lap (a • F i)) K := by rw [lap_smul]; exact hk i p
    have h1 := local_dx_bound hd hM.le hK.le (hm i p) he
    have h2 := local_dy_bound hd hM.le hK.le (hm i p) he
    rw [dx_smul] at h1
    rw [dy_smul] at h2
    exact ⟨h1,h2⟩
  exact ⟨recover (C := 2*M+K+1) (by positivity) (fun i p => (aux i p).1),
    recover (C := 2*M+K+1) (by positivity) (fun i p => (aux i p).2)⟩
end TangentialBound

namespace Tilted
lemma gradient (hf : Tilted ν F) (hl : Tilted ν (fun i => lap (F i)))
    (hc : ∀ i, ContDiff ℝ ∞ (F i)) :
    Tilted ν (fun i => dx (F i)) ∧ Tilted ν (fun i => dy (F i)) :=
  ⟨fun _ hb => ((hf _ hb).gradient (hl _ hb) hc).1,
    fun _ hb => ((hf _ hb).gradient (hl _ hb) hc).2⟩

lemma add (hf : Tilted ν F) (hg : Tilted ν G) : Tilted ν (F+G) := by
  intro b hb
  obtain ⟨C,hC,h⟩ := hf b hb
  obtain ⟨D,hD,k⟩ := hg b hb
  exact ⟨C+D,add_pos hC hD,fun i x => by
    rw [add_mul]; exact (abs_add_le ..).trans (add_le_add (h i x) (k i x))⟩

lemma mul (hf : Growth F) (hg : Tilted ν G) : Tilted ν (F*G) := by
  intro b hb
  obtain ⟨r,hr,C,hC,h⟩ := hf
  obtain ⟨D,hD,k⟩ := hg (b+r) (by positivity)
  refine ⟨C*D,mul_pos hC hD,fun i x => ?_⟩
  simp only [Pi.mul_apply,abs_mul]
  refine (mul_le_mul (h i x) (k i x) (abs_nonneg _) (by positivity)).trans_eq ?_
  rw [mul_mul_mul_comm,← Real.exp_add]
  congr 2; ring
end Tilted

lemma Growth.dilate_line {f : Field} (h : Growth (fun _ : Unit => f)) (a r : ℝ) :
    Growth (fun _ : Unit => a • dilate f r) := by
  obtain ⟨b,hb,C,hC,h⟩ := h
  refine ⟨b*|r|,by positivity,(|a|+1)*C,by positivity,fun i x => ?_⟩
  have he := h i (r*x.1,r*x.2)
  dsimp only at he
  rw [abs_mul,← mul_assoc] at he
  dsimp only
  rw [Pi.smul_apply,smul_eq_mul,abs_mul,mul_assoc]
  exact mul_le_mul (lt_add_one _).le he (abs_nonneg _) (by positivity)

lemma Higher.dilate_growth {n : ℕ} {f : Field} (h : Higher Growth n (fun _ : Unit => f))
    (a r : ℝ) : Higher Growth n (fun _ : Unit => a • dilate f r) := by
  induction n generalizing f a with
  | zero => exact ⟨fun _ => (smooth_dilate (h.1 ()) r).const_smul a,h.2.dilate_line a r⟩
  | succ n ih =>
    refine ⟨ih h.1 _,?_,?_⟩
    · simp only [dx_smul,dx_dilate (h.diff ()),smul_smul]; exact ih h.2.1 _
    · simp only [dy_smul,dy_dilate (h.diff ()),smul_smul]; exact ih h.2.2 _

end Tangential.Rates
