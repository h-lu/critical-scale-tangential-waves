module
public import Proofs.Expansion.Transfer

@[expose] public noncomputable section
namespace Tangential.Wall.Expansion
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

open Jet

variable {δ : ℝ} {F : Data} {f u v : Field}

def First (F : Data) (f : Field) :=
  ∀ p, Tendsto (fun h => F h p) (𝓝[>] 0) (𝓝 (f p))

lemma Series.local_limit (h : Series δ F) (hd : 0 < δ) (hf : First F f) :
    TendstoLocallyUniformlyOn F f (𝓝[>] 0) univ := by
  obtain ⟨C,hC,n,hb⟩ := (h.tail hd hf).2.order
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε x _
  let K := |x.2|+1
  have ht (D : ℝ) : Tendsto (fun t : ℝ => t*D) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds).mul_const D
  refine ⟨{p : Pt | |p.2| ≤ K},mem_nhdsWithin_of_mem_nhds
    (continuous_snd.abs.continuousAt (ge_mem_nhds (show |x.2| < K by unfold K; linarith))),?_⟩
  filter_upwards [hb,small_one,(ht K).eventually (ge_mem_nhds hd),
    (ht (C*(1+K)^n)).eventually (gt_mem_nhds hε)] with t hb hp ht he y hy
  change |y.2| ≤ K at hy
  have hi := hb y ((mul_le_mul_of_nonneg_left hy hp.1.le).trans ht)
  rw [rem_value,abs_div,abs_of_pos hp.1,div_le_iff₀' hp.1] at hi
  rw [Real.dist_eq,abs_sub_comm]
  exact hi.trans_lt (lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (add_le_add (le_refl 1) hy) n) hC.le) hp.1.le) he)

def differential (u v : Field) (x : Pt) : Pt →L[ℝ] ℝ :=
  u x • ContinuousLinearMap.fst ℝ ℝ ℝ + v x • ContinuousLinearMap.snd ℝ ℝ ℝ

lemma actual (h : Differentiable ℝ f) (p : Pt) :
    HasFDerivAt f (differential (dx f) (dy f) p) p := by
  have he : fderiv ℝ f p = differential (dx f) (dy f) p := by
    apply ContinuousLinearMap.ext
    intro z
    rw [Wall.gradient_apply (h p)]
    rfl
  exact he ▸ (h p).hasFDerivAt

def Dx (F : Data) : Data := fun h => dx (F h)
def Dy (F : Data) : Data := fun h => dy (F h)

lemma diff_limit (hd : 0 < δ) (hs : ∀ t, ContDiff ℝ ∞ (F t)) (hf : First F f)
    (hx : Series δ (Dx F)) (hy : Series δ (Dy F))
    (hu : First (Dx F) u) (hv : First (Dy F) v) :
    ∀ p, HasFDerivAt f (differential u v p) p := by
  let X₁ := (ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ)
  let X₂ := (ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have ha := X₁.uniformContinuous.comp_tendstoLocallyUniformlyOn (hx.local_limit hd hu)
  have hb := X₂.uniformContinuous.comp_tendstoLocallyUniformlyOn (hy.local_limit hd hv)
  exact fun p => hasFDerivAt_of_tendstoLocallyUniformlyOn isOpen_univ (ha.add hb)
    (fun t z _ => actual ((hs t).differentiable (by simp)) z) (fun z _ => hf z) (mem_univ p)

end Tangential.Wall.Expansion
