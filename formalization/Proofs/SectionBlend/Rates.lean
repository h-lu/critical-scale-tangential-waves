module
public import Proofs.SectionSample.Tracking

/-! Uniform estimates for families of translated and locally assembled sections in fast coordinates. -/
@[expose] public noncomputable section
namespace Tangential.SectionBlend
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open SectionSample SectionJets Deformation Rates

variable {ι κ : Type*} {F G : ι → Field} {r : ℝ}

def Control (r : ℝ) (F : ι → Field) := ∀ k, Higher (Bound r) k F

lemma mixed_germ {f g : Field} {p : Pt} (he : f =ᶠ[𝓝 p] g) (i j : ℕ) :
    mixed f i j p = mixed g i j p := by
  have hi : (fun s => iteratedDeriv j (fun z => f (s,z)) p.2) =ᶠ[𝓝 p.1]
      (fun s => iteratedDeriv j (fun z => g (s,z)) p.2) := by
    have hc : Continuous (fun s : ℝ => (s,p.2)) := continuous_id.prodMk continuous_const
    filter_upwards [(hc.tendsto p.1).eventually he.eventually_nhds] with s hs
    have hk : (fun z => f (s,z)) =ᶠ[𝓝 p.2] (fun z => g (s,z)) :=
      ((show Continuous (fun z : ℝ => (s,z)) from continuous_const.prodMk continuous_id).tendsto p.2).eventually hs
    exact hk.iteratedDeriv_eq j
  exact hi.iteratedDeriv_eq i

namespace Control
lemma smooth (h : Control r F) : ∀ n, ContDiff ℝ ∞ (F n) := (h 0).1

lemma mixed_est (h : Control r F) (i j : ℕ) : Bound r (fun n => mixed (F n) i j) :=
  (h (i+j)).mixed

lemma add (h : Control r F) (k : Control r G) : Control r (F+G) :=
  fun m => Higher.add Bound.add (h m) (k m)

lemma sub (h : Control r F) (k : Control r G) : Control r (F-G) :=
  fun m => Higher.sub (fun hu hv => by rw [sub_eq_add_neg]; exact hu.add hv.neg)
    (h m) (k m)

lemma mul (h : Control 0 F) (k : Control r G) : Control r (F*G) :=
  fun m => Higher.mul Bound.add (fun hf hg => by simpa only [zero_add] using hf.mul hg)
    (h m) (k m)

lemma localize {H : κ → Field} (h : Control r F)
    (he : ∀ n p, ∃ i, H n =ᶠ[𝓝 p] F i) : Control r H := by
  refine ordered (fun n => contDiff_iff_contDiffAt.mpr fun p => ?_) (fun i j => ?_)
  · obtain ⟨i,hi⟩ := he n p
    exact (h.smooth i).contDiffAt.congr_of_eventuallyEq hi
  obtain ⟨C,hC,hb⟩ := h.mixed_est i j
  refine ⟨C,hC,fun n p => ?_⟩
  obtain ⟨l,hl⟩ := he n p
  dsimp only
  rw [mixed_germ hl]
  exact hb _ _

lemma move (h : Control r F) (σ : κ → ι) (z : κ → ℝ) :
    Control r (fun n => shift (F (σ n)) (z n)) := by
  refine ordered (fun n => smooth_shift (h.smooth _) _) (fun i j => ?_)
  obtain ⟨C,hC,hb⟩ := h.mixed_est i j
  refine ⟨C,hC,fun n p => ?_⟩
  dsimp only
  rw [mixed_shift (h.smooth _)]
  exact hb _ (p.1,p.2+z n)

lemma bounded {V : ℕ → Field} (h : Control r V) (hr : r ≤ 0) : SmoothLimit.Bounded V := by
  intro k
  refine (h k).map (fun _ hh K _ => ?_)
  obtain ⟨C,hC,hb⟩ := hh.mono hr
  refine ⟨C,hC,Filter.Eventually.of_forall fun n p _ => ?_⟩
  simpa only [zero_mul,exp_zero,mul_one] using hb n p

end Control

end Tangential.SectionBlend
