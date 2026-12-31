module
public import Proofs.Plane.Interior
public import Proofs.Plane.Mixed

/-! Uniform exponential estimates for families on the full plane. A signed
rate below zero denotes decay, so the same local estimate applies both to
the confining profile and to the deficit. -/
@[expose] public noncomputable section
namespace Tangential
namespace Rates
open Set
open scoped ContDiff

variable {ι : Type*}

def Bound (r : ℝ) (F : ι → Field) := ∃ C : ℝ, 0 < C ∧
    ∀ i x, |F i x| ≤ C * Real.exp (r * |x.1|)

def Growth (F : ι → Field) := ∃ r, 0 ≤ r ∧ Bound r F
def Rapid (F : ι → Field) := ∀ b : ℝ, 0 < b → Bound (-b) F

variable {r s : ℝ} {F G : ι → Field}

lemma Bound.mono (h : Bound r F) (h' : r ≤ s) : Bound s F := by
  obtain ⟨C,hC,h⟩ := h
  exact ⟨C,hC,fun i x => (h i x).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h' (abs_nonneg _))) hC.le)⟩

lemma Bound.add (h : Bound r F) (h' : Bound r G) : Bound r (F+G) := by
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨D,hD,h'⟩ := h'
  refine ⟨C+D,by positivity,fun i x => ?_⟩
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add (h i x) (h' i x))
lemma Bound.neg (h : Bound r F) : Bound r (-F) := by
  simpa [Bound] using h

lemma Bound.mul (h : Bound r F) (h' : Bound s G) : Bound (r+s) (F*G) := by
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨D,hD,h'⟩ := h'
  refine ⟨C*D,by positivity,fun i x => ?_⟩
  rw [add_mul,Real.exp_add,Pi.mul_apply,Pi.mul_apply,abs_mul,mul_mul_mul_comm]
  exact mul_le_mul (h i x) (h' i x) (abs_nonneg _) (by positivity)

lemma Growth.add (h : Growth F) (h' : Growth G) : Growth (F+G) := by
  obtain ⟨r,hr,h⟩ := h
  obtain ⟨s,_,h'⟩ := h'
  exact ⟨max r s,hr.trans (le_max_left _ _),
    (h.mono (le_max_left _ _)).add (h'.mono (le_max_right _ _))⟩
lemma Growth.sub (h : Growth F) (h' : Growth G) : Growth (F-G) := by
  obtain ⟨s,hs,h'⟩ := h'
  rw [sub_eq_add_neg]
  exact h.add ⟨s,hs,h'.neg⟩
lemma Growth.mul (h : Growth F) (h' : Growth G) : Growth (F*G) := by
  obtain ⟨r,hr,h⟩ := h
  obtain ⟨s,hs,h'⟩ := h'
  exact ⟨r+s,add_nonneg hr hs,h.mul h'⟩
lemma Rapid.add (h : Rapid F) (h' : Rapid G) : Rapid (F+G) :=
  fun _ hb => (h _ hb).add (h' _ hb)
lemma Rapid.sub (h : Rapid F) (h' : Rapid G) : Rapid (F-G) := by
  rw [sub_eq_add_neg]
  exact h.add fun b hb => (h' b hb).neg
lemma Rapid.growth (h : Rapid F) : Growth F :=
  ⟨0,le_rfl,(h _ one_pos).mono (by norm_num)⟩
lemma Growth.mul_rapid (h : Growth F) (h' : Rapid G) : Rapid (F*G) := by
  obtain ⟨r,hr,h⟩ := h
  exact fun b hb => (h.mul (h' (r+b) (by linarith))).mono (by linarith)

lemma Bound.localize (h : Bound r F) : ∃ C, 0 < C ∧ ∀ i p,
    Uniform (square p 1) (Real.exp (-(r*|p.1|)) • F i) C := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C * Real.exp |r|,by positivity,fun i p y hy => ?_⟩
  have hh : |(|y.1|-|p.1|)| ≤ 1 := (abs_abs_sub_abs_le _ _).trans hy.1
  have hm : -(r*|p.1|)+r*|y.1| ≤ |r| := by
    have hh' := mul_le_mul_of_nonneg_left hh (abs_nonneg r)
    rw [← abs_mul,mul_one] at hh'
    linarith [(abs_le.mp hh').2]
  rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (Real.exp_pos _)]
  refine (mul_le_mul_of_nonneg_left (h i y) (Real.exp_pos _).le).trans ?_
  rw [mul_left_comm,← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hm) hC.le

lemma Bound.recover {C : ℝ} (hC : 0 < C)
    (h : ∀ i p, |Real.exp (-(r*|p.1|))*F i p| ≤ C) : Bound r F := by
  refine ⟨C,hC,fun i p => ?_⟩
  have hl := h i p
  rw [abs_mul,abs_of_pos (Real.exp_pos _),Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)] at hl
  exact hl.trans_eq (mul_comm _ _)

lemma Bound.gradient (h : Bound r F) (hl : Bound r (fun i => lap (F i)))
    (hc : ∀ i, ContDiff ℝ ∞ (F i)) :
    Bound r (fun i => dx (F i)) ∧ Bound r (fun i => dy (F i)) := by
  obtain ⟨M,hM,hm⟩ := h.localize
  obtain ⟨K,hK,hk⟩ := hl.localize
  have aux (i : ι) (p : Pt) :
      |Real.exp (-(r*|p.1|)) * dx (F i) p| ≤ 2*M+K+1 ∧
      |Real.exp (-(r*|p.1|)) * dy (F i) p| ≤ 2*M+K+1 := by
    let a := Real.exp (-(r*|p.1|))
    have hd : ContDiff ℝ 2 (a • F i) := (c2 (hc i)).const_smul a
    have he : Uniform (square p 1) (lap (a • F i)) K := by rw [lap_smul]; exact hk i p
    have h1 := local_dx_bound hd hM.le hK.le (hm i p) he
    have h2 := local_dy_bound hd hM.le hK.le (hm i p) he
    rw [dx_smul] at h1
    rw [dy_smul] at h2
    exact ⟨h1,h2⟩
  exact ⟨Bound.recover (C := 2*M+K+1) (by positivity) (fun i p => (aux i p).1),
    Bound.recover (C := 2*M+K+1) (by positivity) (fun i p => (aux i p).2)⟩

lemma Growth.gradient (h : Growth F) (hl : Growth (fun i => lap (F i)))
    (hc : ∀ i, ContDiff ℝ ∞ (F i)) :
    Growth (fun i => dx (F i)) ∧ Growth (fun i => dy (F i)) := by
  obtain ⟨r,hr,h⟩ := h
  obtain ⟨s,_,hl⟩ := hl
  obtain ⟨hx,hy⟩ := (h.mono (le_max_left r s)).gradient (hl.mono (le_max_right _ _)) hc
  exact ⟨⟨_,hr.trans (le_max_left _ _),hx⟩,⟨_,hr.trans (le_max_left _ _),hy⟩⟩

lemma Rapid.gradient (h : Rapid F) (hl : Rapid (fun i => lap (F i)))
    (hc : ∀ i, ContDiff ℝ ∞ (F i)) :
    Rapid (fun i => dx (F i)) ∧ Rapid (fun i => dy (F i)) :=
  ⟨fun _ hb => ((h _ hb).gradient (hl _ hb) hc).1,
    fun _ hb => ((h _ hb).gradient (hl _ hb) hc).2⟩

end Rates
end Tangential

