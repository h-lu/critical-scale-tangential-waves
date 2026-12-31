module
public import Proofs.Data.Rate

/-! Normal barriers for fields with tangential growth. -/
@[expose] public noncomputable section
namespace Tangential.Data
open Set
open scoped ContDiff

def plane (a b : ℝ) : Field := fun x => Real.exp (a*x.1+b*x.2)
def both (a b : ℝ) : Field := plane a b + plane a (-b)

lemma plane_reg (a b : ℝ) : ContDiff ℝ 2 (plane a b) := by unfold plane; fun_prop
lemma both_reg (a b : ℝ) : ContDiff ℝ 2 (both a b) := (plane_reg ..).add (plane_reg ..)
lemma both_pos (a b : ℝ) (x : Pt) : 0 < both a b x :=
  add_pos (Real.exp_pos _) (Real.exp_pos _)
lemma plane_dx (a b : ℝ) : dx (plane a b) = a • plane a b := by
  ext x
  have h := ((((hasDerivAt_id' x.1).const_mul a).add_const (b*x.2)).exp).deriv
  exact h.trans (by simp [plane,mul_comm])
lemma plane_dy (a b : ℝ) : dy (plane a b) = b • plane a b := by
  ext x
  have h := ((((hasDerivAt_id' x.2).const_mul b).const_add (a*x.1)).exp).deriv
  exact h.trans (by simp [plane,mul_comm])

lemma plane_lap (a b : ℝ) (x : Pt) : lap (plane a b) x = (a^2+b^2)*plane a b x := by
  simp only [lap,plane_dx,plane_dy,dx_smul,dy_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]; ring
lemma both_lap (a b : ℝ) (x : Pt) : lap (both a b) x = (a^2+b^2)*both a b x := by
  rw [both,lap_add (plane_reg ..).contDiffAt (plane_reg ..).contDiffAt,
    plane_lap,plane_lap,Pi.add_apply]; ring

lemma both_ge (a b : ℝ) (x : Pt) : Real.exp (a*x.1+b*|x.2|) ≤ both a b x := by
  rcases le_total 0 x.2 with hx|hx
  · rw [abs_of_nonneg hx]; exact le_add_of_nonneg_right (Real.exp_pos _).le
  rw [abs_of_nonpos hx,mul_neg,← neg_mul]
  exact le_add_of_nonneg_left (Real.exp_pos _).le

lemma both_le (a : ℝ) {b : ℝ} (hb : 0 ≤ b) (x : Pt) :
    both a b x ≤ 2*Real.exp (a*x.1+b*|x.2|) := by
  rw [two_mul]
  apply add_le_add
  · exact Real.exp_le_exp.mpr (add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_abs_self _) hb))
  · rw [plane,neg_mul,← mul_neg]
    exact Real.exp_le_exp.mpr (add_le_add le_rfl (mul_le_mul_of_nonneg_left (neg_le_abs _) hb))

variable {D : Field} {C R a b ν : ℝ}
def side (a R : ℝ) := {x : Pt | R ≤ a*x.1}

lemma linear_le (hC : 0 < C) (hb : 0 < b) (ha : a^2 = 1)
    (hD : ContDiff ℝ 2 D) (hg : ∀ x, D x ≤ C * Real.exp (ν*|x.2|))
    (hl : ∀ x ∈ side a R, 0 < D x → (1+b^2+4*ν^2)*D x ≤ lap D x)
    (y : Pt) (hy : y ∈ side a R) :
    D y ≤ (C*Real.exp (b*R))*both (-b*a) ν y := by
  let M := C*Real.exp (b*R)
  have hm : 0 < M := by unfold M; positivity
  let f := M • both (-b*a) ν
  let g := both 0 (2*ν)
  have hf : ContDiff ℝ 2 f := (both_reg (-b*a) ν).const_smul M
  have he : ContDiff ℝ 2 g := both_reg ..
  have hd (x : Pt) : 0 < f x := mul_pos hm (both_pos ..)
  have ht (x : Pt) : 0 < g x := both_pos ..
  by_contra! hn
  let δ := (D y-f y)/(2*g y)
  have hδ : 0 < δ := div_pos (sub_pos.mpr hn) (by have := ht y; positivity)
  have hδ' : δ*(2*g y) = D y-f y := div_mul_cancel₀ _ (by have := ht y; positivity)
  have hk : ContDiff ℝ 2 (δ • g) := he.const_smul δ
  have hdf : ContDiff ℝ 2 (D-f) := hD.sub hf
  have hq : ContDiff ℝ 2 (D-f-δ • g) := hdf.sub hk
  suffices h : (D-f-δ • g) y ≤ 0 by
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at h
    change f y < D y at hn
    linarith only [hδ',h,hn]
  refine compare_nonpos (isClosed_le continuous_const (continuous_const.mul continuous_fst))
    hq.continuous.continuousOn (fun _ _ => hq.contDiffAt) ⟨C^2/(4*δ),?_⟩ ?_ ?_ y hy
  · intro x _
    have hu : Real.exp (ν*|x.2|)^2 ≤ g x := by
      rw [sq,← Real.exp_add]
      refine le_trans (le_of_eq ?_) (both_ge 0 (2*ν) x)
      congr 1; ring
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    rw [le_div_iff₀ (by positivity)]
    linarith only [sq_nonneg (2*δ*Real.exp (ν*|x.2|)-C),
      mul_le_mul_of_nonneg_left (hg x) hδ.le,mul_pos hδ (hd x),
      mul_le_mul_of_nonneg_left hu (sq_nonneg δ)]
  · intro x hx hx'
    have hx0 : R = a*x.1 := le_antisymm hx (le_of_not_gt fun h =>
      hx' (mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
        ((isOpen_lt continuous_const (continuous_const.mul continuous_fst)).mem_nhds h)
        (fun _ hl => hl.le))))
    have he' : C*Real.exp (ν*|x.2|) ≤ f x := by
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (both_ge (-b*a) ν x) hm.le)
      unfold M; rw [mul_assoc,← Real.exp_add,hx0]; congr 2; ring
    exact sub_nonpos.mpr ((sub_nonpos.mpr ((hg x).trans he')).trans (mul_pos hδ (ht x)).le)
  · intro r hr
    refine ⟨r,hr,fun x hx hx' => ?_⟩
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at hx'
    have h1 := hl x (interior_subset hx) (by linarith [hd x,mul_pos hδ (ht x)])
    have h2 : lap f x = (b^2+ν^2)*f x := by
      unfold f
      rw [lap_smul,Pi.smul_apply,smul_eq_mul,both_lap,mul_pow,ha]
      simp only [Pi.smul_apply,smul_eq_mul]; ring
    have h3 : lap g x = 4*ν^2*g x := by unfold g; rw [both_lap]; ring
    rw [lap_sub hdf.contDiffAt hk.contDiffAt,lap_sub hD.contDiffAt hf.contDiffAt,
      lap_smul δ,Pi.smul_apply,smul_eq_mul,h2,h3]
    have hs := mul_le_mul_of_nonneg_left hx' (show 0 ≤ b^2+4*ν^2 by positivity)
    linarith only [h1,hx',hs,hd x,mul_pos hδ (ht x),mul_nonneg (sq_nonneg ν) (hd x).le,
      mul_nonneg (sq_nonneg b) (mul_pos hδ (ht x)).le,mul_pos (by positivity : 0 < b^2+4*ν^2) hr]

end Tangential.Data
