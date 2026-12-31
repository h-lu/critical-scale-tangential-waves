module
public import Proofs.SectionCut.Compose

/-! A compact normal cutoff and a bounded extension of the signed distance on its support. -/
@[expose] public noncomputable section
namespace Tangential.SectionCut
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open SectionSample SectionBlend SectionJets Deformation Rates GrowingFlux

def trim : Line := patch 1
def clip : Line := fun x => x * patch 4 x

lemma patch_full {T x : ℝ} (ht : 0 < T) (hx : |x| ≤ T/4) : patch T x = 1 := by
  obtain ⟨ha,hb⟩ := abs_le.mp hx
  rw [patch,ramp_left ht hb,ramp_right ht (by linarith),sub_zero]

lemma trim_reg : RegularLine trim := by
  refine regular_off (R:=1) (patch_reg _) (fun z hz => ⟨0,by simp,?_⟩)
  exact patch_zero one_pos (fun h => hz (Ioc_subset_Icc_self h))

lemma trim_zero {x : ℝ} (hx : 1 < |x|) : trim =ᶠ[𝓝 x] 0 :=
  patch_zero one_pos fun h => hx.not_ge (abs_le.mpr ⟨h.1.le,h.2⟩)

lemma trim_one : trim 0 = 1 := patch_full one_pos (by norm_num)

lemma clip_reg : RegularLine clip := by
  refine regular_off (R:=4) (contDiff_id.mul (patch_reg _)) (fun z hz => ⟨0,by simp,?_⟩)
  have he := patch_zero (show (0:ℝ) < 4 by norm_num) (x:=z) (fun h => hz (Ioc_subset_Icc_self h))
  filter_upwards [he] with x hx
  change x*patch 4 x = 0
  rw [hx,Pi.zero_apply,mul_zero]

lemma clip_eq {x : ℝ} (hx : |x| ≤ 1) : clip x = x := by
  rw [clip,patch_full (by norm_num) (by linarith),mul_one]

lemma clip_bound (x : ℝ) : |clip x| ≤ 4 := by
  by_cases hx : |x| ≤ 4
  · have hh (z) : ramp 4 z ∈ Icc (0:ℝ) 1 :=
      ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
    rw [clip,abs_mul]
    refine (mul_le_of_le_one_right (abs_nonneg _) ?_).trans hx
    rw [patch,abs_le]
    constructor <;> linarith [(hh x).1,(hh x).2,(hh (x+4)).1,(hh (x+4)).2]
  have hz := patch_zero (show (0:ℝ) < 4 by norm_num) (x:=x) (fun h => hx (abs_le.mpr ⟨h.1.le,h.2⟩))
  rw [clip,hz.self_of_nhds,Pi.zero_apply,mul_zero,abs_zero]
  norm_num

def mask (h : ℝ) : Field := fun p => trim (√h*p.1)
def cut (h : ℝ) (F : Field) := mask h * F

lemma cut_off {h : ℝ} {p : Pt} (F : Field) (hp : 1 < |√h*p.1|) :
    cut h F =ᶠ[𝓝 p] 0 := by
  have hc : Continuous (fun x : Pt => √h*x.1) := continuous_const.mul continuous_fst
  filter_upwards [(hc.tendsto p).eventually (trim_zero hp)] with q hq
  change trim (√h*q.1) * F q = 0
  rw [hq,Pi.zero_apply,zero_mul]

lemma cut_pos_zero {h : ℝ} {F : Field} (hf : ∀ p, 0 < F p) (z : ℝ) : 0 < cut h F (0,z) := by
  simp only [cut,mask,Pi.mul_apply,mul_zero,trim_one,one_mul]
  exact hf _

end Tangential.SectionCut
