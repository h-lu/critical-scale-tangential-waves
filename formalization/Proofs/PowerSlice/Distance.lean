module
public import Proofs.PowerSlice.Decay

/-! Uniform normal L² convergence on bounded tangential intervals. -/
@[expose] public noncomputable section
namespace Tangential.PowerSlice
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PowerSelect PowerNorm PowerWindow TubeMeasure Deformation ModeIntegral
open scoped RealInnerProductSpace

variable {g : Geometry} {c : Cells} {h ρ k y Z t T s B K C : ℝ}
  {u V R f : Field} {p : Pt} {P : Wall.Layer.Patch g} {l j n : ℕ}

variable {M : ℝ} {q : Line}

variable {a d : ℝ} {r w v : Field}

variable {z : ℝ} {F H₀ : Solutions} {H : Steps}


lemma fixed (e : Test ρ H F f) (hf : ContDiff ℝ ∞ f) :
    Background ρ H (fun _ => f) f := by
  refine ⟨fun _ => hf,fun _ => ?_,fun x X hx => (hf.continuous.tendsto x).comp hx,hf.continuous⟩
  obtain ⟨a,M,ha,hM,he⟩ := e.limit_bound
  refine ⟨M,hM,Eventually.of_forall fun n p _ _ => (he p).trans ?_⟩
  exact mul_le_of_le_one_right hM.le
    (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (abs_nonneg _)))

lemma identity (hf : MemLp (slice f z) 2) (hr : MemLp (slice r z) 2) :
    (∫ s, ((slice f z - slice r z) s)^2) =
      proj f f z + proj r r z - 2*proj f r z := by
  have hi : Integrable (fun s => slice f z s * slice f z s) := hf.integrable_mul hf
  have hj : Integrable (fun s => slice r z s * slice r z s) := hr.integrable_mul hr
  have hk : Integrable (fun s => slice r z s * slice f z s) := hr.integrable_mul hf
  change _ = (∫ s, slice f z s * slice f z s) + (∫ s, slice r z s * slice r z s) -
    2*(∫ s, slice r z s * slice f z s)
  rw [← integral_add hi hj,← integral_const_mul]
  erw [← integral_sub (hi.add hj) (hk.const_mul (2:ℝ))]
  apply integral_congr_ae
  filter_upwards with s
  simp only [Pi.sub_apply,Pi.add_apply]
  ring

lemma approx (e : Test ρ H F f) (hf : ContDiff ℝ ∞ f) (hn : ∀ z, proj f f z = 1)
    (hT : 0 < T) :
    ∀ᶠ n in atTop, ∀ z ∈ span ρ T, Bound volume (slice (F n) z - slice f z) (1/T) := by
  obtain ⟨_,_,hb⟩ := test_bound e
  obtain ⟨_,_,hl⟩ := test_limit e
  refine PowerFull.uniform isCompact_Icc fun t Z hz => ?_
  have h := ((e.read e.bg hz).add_const 1).sub ((e.read (fixed e hf) hz).const_mul 2)
  rw [hn t,show (1:ℝ)+1-2*1 = 0 by norm_num] at h
  filter_upwards [hb,h.eventually (ge_mem_nhds (show 0 < (1/T)^2 by positivity))] with n hm he
  refine from_square ((hm (Z n)).mem.sub (hl (Z n)).mem) (by positivity) ?_
  rw [identity (hm (Z n)).mem (hl (Z n)).mem,hn]
  exact he

end Tangential.PowerSlice
