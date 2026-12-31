module
public import Waves.Phase
public import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! Smooth scalar cutoffs and global bounds on the derivatives of compactly supported coefficients. -/
@[expose] public noncomputable section
namespace Tangential.PhaseSeries
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U : Set E} {f : E → ℝ} {x : E} {ζ : Line}
  {i j k m n : ℕ} {δ a C r R : ℝ}

lemma cutoff (hR : r < R) : ∃ ζ : Line, Cutoff ζ r R := by
  obtain ⟨ψ,hs,_,hh,_,ht⟩ := (isCompact_Icc (a:=-r) (b:=r)).exists_contDiff_cutoff
    (isOpen_Ioo (a:=-R) (b:=R)) (Icc_subset_Ioo (neg_lt_neg hR) hR)
  exact ⟨ψ,hs,fun x hx => interior_subset (hh (abs_le.mp hx)),ht⟩

lemma compact_support (h : Cutoff ζ r R) : HasCompactSupport ζ :=
  (isCompact_Icc (a:=-R) (b:=R)).of_isClosed_subset (isClosed_tsupport ζ)
    (h.2.2.trans Ioo_subset_Icc_self)

lemma vanishes (h : Cutoff ζ r R) (hx : R ≤ |a|) : ζ a = 0 :=
  image_eq_zero_of_notMem_tsupport (fun ha => hx.not_gt (abs_lt.mpr (h.2.2 ha)))

lemma supported_bound (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, ‖iteratedFDeriv ℝ k f x‖ ≤ C := by
  have hh := hf.continuous_iteratedFDeriv (m:=k) (by simp)
  obtain ⟨D,hD⟩ := (hc.iteratedFDeriv (𝕜:=ℝ) k).isCompact.exists_bound_of_continuousOn hh.continuousOn
  refine ⟨|D|+1,by positivity,fun x => ?_⟩
  by_cases hx : x ∈ tsupport (iteratedFDeriv ℝ k f)
  · exact (hD x hx).trans ((le_abs_self _).trans (lt_add_one _).le)
  rw [image_eq_zero_of_notMem_tsupport hx,norm_zero]
  positivity

def pulse (ζ : Line) (j : ℕ) : Line := fun x => ζ x * x^j

lemma pulse_smooth (h : Cutoff ζ r R) (j : ℕ) : ContDiff ℝ ∞ (pulse ζ j) :=
  h.1.mul (contDiff_id.pow j)

lemma pulse_bound (h : Cutoff ζ r R) (j k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, ‖iteratedFDeriv ℝ k (pulse ζ j) x‖ ≤ C :=
  supported_bound (pulse_smooth h j) (compact_support h).mul_right k

end Tangential.PhaseSeries
