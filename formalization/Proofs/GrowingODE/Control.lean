module
public import Proofs.GrowingWeak.Scalar

/-! Local L² control of both Cauchy data of a scalar normal coefficient. -/
@[expose] public noncomputable section
namespace Tangential.GrowingODE
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation GrowingWeak

variable {u : Line} {a t x y M : ℝ}

def window (t : ℝ) := Icc (t-1) (t+1)
def cost (u : Line) (t : ℝ) := ∫ z in window t, u z ^ 2

lemma find_small (hu : Continuous u) (hM : 0 < M) (hb : cost u t ≤ M^2)
    (hl : t-1 ≤ x) (hr : y ≤ t+1) (hd : y-x = 1/2) :
    ∃ z ∈ Icc x y, |u z| ≤ 2*M := by
  by_contra! hn
  have h : (∫ _ : ℝ in Icc x y, (2*M)^2) ≤ ∫ z in Icc x y, u z ^ 2 := by
    refine setIntegral_mono_on (continuous_const.continuousOn.integrableOn_compact isCompact_Icc)
      ((hu.pow 2).continuousOn.integrableOn_compact isCompact_Icc) measurableSet_Icc fun z hz => ?_
    rw [← sq_abs (u z)]
    exact pow_le_pow_left₀ (by positivity) (hn z hz).le _
  have hs : (∫ z in Icc x y, u z^2) ≤ cost u t :=
    setIntegral_mono_set ((hu.pow 2).continuousOn.integrableOn_compact isCompact_Icc)
      (Eventually.of_forall fun z => sq_nonneg (u z)) (Eventually.of_forall (Icc_subset_Icc hl hr))
  rw [setIntegral_const,Real.volume_real_Icc,hd,max_eq_left (by norm_num),smul_eq_mul] at h
  nlinarith only [h,hs,hb,sq_pos_of_pos hM]

lemma abs_cost (hu : Continuous u) (hM : 0 < M) (hb : cost u t ≤ M^2) :
    (∫ z in window t, |u z|) ≤ 2*M := by
  have h1 : IntegrableOn (fun z => u z^2) (window t) :=
    (hu.pow 2).continuousOn.integrableOn_compact isCompact_Icc
  have h2 : IntegrableOn (fun _ : ℝ => M^2) (window t) :=
    continuous_const.continuousOn.integrableOn_compact isCompact_Icc
  have h : (∫ z in window t, 2*M*|u z|) ≤ ∫ z in window t, u z^2 + M^2 := by
    refine integral_mono ((hu.abs.continuousOn.integrableOn_compact isCompact_Icc).const_mul _)
      (h1.add h2) (fun z => ?_)
    nlinarith only [sq_nonneg (|u z|-M),sq_abs (u z)]
  rw [integral_const_mul,integral_add h1 h2,setIntegral_const,window,Real.volume_real_Icc,
    show (t+1)-(t-1) = 2 by ring,max_eq_left (by norm_num),smul_eq_mul] at h
  unfold window
  unfold cost window at hb
  apply le_of_mul_le_mul_left _ hM
  linarith only [h,hb,sq_nonneg M]

lemma slope_change (hu : Scalar a u) (hM : 0 < M) (hb : cost u t ≤ M^2)
    (hx : x ∈ window t) (hy : y ∈ window t) (hxy : x ≤ y) :
    |deriv u y - deriv u x| ≤ |a| *(2*M) := by
  have hc := hu.1.continuous
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun z _ => hu.2 z) ((continuous_const.mul hc).intervalIntegrable x y)
  rw [← he,intervalIntegral.integral_of_le hxy,integral_const_mul,abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg a)
  have hh : (∫ z in Ioc x y, |u z|) ≤ ∫ z in window t, |u z| :=
    setIntegral_mono_set (hc.abs.continuousOn.integrableOn_compact isCompact_Icc)
      (Eventually.of_forall fun z => abs_nonneg (u z))
      (Eventually.of_forall (Ioc_subset_Icc_self.trans (Icc_subset_Icc hx.1 hy.2)))
  exact (abs_integral_le_integral_abs ..).trans (hh.trans (abs_cost hc hM hb))

lemma pointwise (hu : Scalar a u) (hM : 0 < M) (hb : cost u t ≤ M^2) :
    |u t| + |deriv u t| ≤ (10+4*|a|)*M := by
  have hc := hu.1.continuous
  obtain ⟨x,hx,he⟩ := find_small (x:=t-1) (y:=t-1/2) hc hM hb le_rfl (by linarith) (by ring)
  obtain ⟨y,hy,hf⟩ := find_small (x:=t+1/2) (y:=t+1) hc hM hb (by linarith) le_rfl (by ring)
  have hxy : 1 ≤ y-x := by linarith [hx.2,hy.1]
  obtain ⟨s,hs,hg⟩ := exists_deriv_eq_slope u (show x < y by linarith) hc.continuousOn
    hu.1.differentiableOn
  have h0 : |deriv u s| ≤ 4*M := by
    rw [hg,abs_div,abs_of_pos (show 0 < y-x by linarith)]
    refine (div_le_self (abs_nonneg _) hxy).trans ?_
    linarith only [abs_sub (u y) (u x),he,hf]
  have h1 : s ∈ window t := ⟨hx.1.trans hs.1.le,hs.2.le.trans hy.2⟩
  have h2 (z : ℝ) (hz : z ∈ window t) : ‖deriv u z‖ ≤ 4*M + |a| *(2*M) := by
    have hh : |deriv u z - deriv u s| ≤ |a| *(2*M) := by
      rcases le_total s z with h|h
      · exact slope_change hu hM hb h1 hz h
      rw [abs_sub_comm]
      exact slope_change hu hM hb hz h1 h
    rw [Real.norm_eq_abs]
    linarith only [h0,hh,abs_sub_abs_le_abs_sub (deriv u z) (deriv u s)]
  have ht : t ∈ window t := ⟨by linarith,by linarith⟩
  have h3 := (convex_Icc (t-1) (t+1)).norm_image_sub_le_of_norm_deriv_le
    (fun z _ => hu.1 z) h2 (show x ∈ window t from ⟨hx.1,by linarith [hx.2]⟩) ht
  have h4 := h2 t ht
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by linarith [hx.2] : 0 ≤ t-x)] at h3
  rw [Real.norm_eq_abs] at h4
  have h5 := mul_le_of_le_one_right (show 0 ≤ 4*M+|a| *(2*M) by positivity)
    (by linarith [hx.1] : t-x ≤ 1)
  linarith only [h3,h4,h5,he,abs_sub_abs_le_abs_sub (u t) (u x)]

end Tangential.GrowingODE

