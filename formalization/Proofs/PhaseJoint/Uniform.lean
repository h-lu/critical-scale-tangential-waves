module
public import Proofs.PhaseJoint.Norm

/-! Exponential estimates in the joint multilinear norm, locally and on compact parameter sets. -/
@[expose] public noncomputable section
namespace Tangential.PhaseJoint
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PhaseDecay
open scoped BigOperators

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U : Set E} {f g : E → Line} {p : E} {a B M : ℝ}

variable {n : ℕ} {u : Line} {v : E} {k : E → ℝ}

lemma collect {X : Type*} [TopologicalSpace X] {K : Set X} (hk : IsCompact K)
    {P : ℝ → X → Prop} (hm : ∀ {a b : ℝ}, a ≤ b → ∀ x, P a x → P b x)
    (h : ∀ x ∈ K, ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in 𝓝 x, P C y) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K, P C x := by
  refine hk.induction_on (p:=fun S => ∃ C : ℝ, 0 < C ∧ ∀ x ∈ S, P C x)
    ⟨1,one_pos,by simp⟩ ?_ ?_ ?_
  · rintro s t hs ⟨C,hC,ht⟩
    exact ⟨C,hC,fun x hx => ht x (hs hx)⟩
  · rintro s t ⟨B,hB,hs⟩ ⟨C,hC,ht⟩
    refine ⟨max B C,hB.trans_le (le_max_left ..),fun x hx => ?_⟩
    exact hx.elim (fun h => hm (le_max_left ..) x (hs x h))
      (fun h => hm (le_max_right ..) x (ht x h))
  intro x hx
  obtain ⟨C,hC,hh⟩ := h x hx
  exact ⟨{y | P C y},mem_nhdsWithin_of_mem_nhds hh,C,hC,fun _ h => h⟩

variable [FiniteDimensional ℝ E]

def size (m : ℕ) (f : E → Line) (p : E) (s : ℝ) :=
  ‖iteratedFDeriv ℝ m (Function.uncurry f) (p,s)‖

theorem fast (h : Family U f) (m : ℕ) : Fast U (size m f) := by
  induction m generalizing f with
  | zero =>
    simpa only [Fast,size,norm_iteratedFDeriv_zero,Real.norm_eq_abs,abs_abs,
      Function.uncurry_apply_pair] using h.param.fast
  | succ m ih =>
    intro p hp a ha
    let b := Module.finBasis ℝ (E × ℝ)
    choose C hC hh using fun i => ih (stable h (b i)) p hp a ha
    have hb := Finset.sum_nonneg (s:=Finset.univ) (fun i _ =>
      mul_nonneg (cost_nonneg b i) (hC i).le)
    refine ⟨_,add_pos_of_nonneg_of_pos hb one_pos,?_⟩
    filter_upwards [h.opened.mem_nhds hp,eventually_all.mpr hh] with q hq hq' s
    rw [size,abs_of_nonneg (norm_nonneg _)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (lt_add_one _).le (exp_pos _).le)
    refine norm_step b (G:=fun i => Function.uncurry (dir (b i) f))
      (smoothAt h hq s) ?_ (fun i => (le_abs_self _).trans (hq' i s))
    intro i
    filter_upwards [continuousAt_fst.eventually (h.opened.mem_nhds hq)] with z hz
    exact direction h hz (b i)

theorem compact (h : Family U f) {K : Set E} (hk : IsCompact K) (hs : K ⊆ U)
    (m : ℕ) (ha : 0 < a) :
    ∃ B : ℝ, 0 < B ∧ ∀ p ∈ K, ∀ s, exp (a*|s|) *
      ‖iteratedFDeriv ℝ m (Function.uncurry f) (p,s)‖ ≤ B := by
  obtain ⟨B,hB,hb⟩ := collect hk
    (P:=fun B p => ∀ s, |size m f p s| ≤ B*exp (-a*|s|))
    (fun h _ he s => (he s).trans (mul_le_mul_of_nonneg_right h (exp_pos _).le))
    (fun p hp => fast h m p (hs hp) a ha)
  refine ⟨B,hB,fun p hp s => ?_⟩
  have ht := hb p hp s
  rw [size,abs_of_nonneg (norm_nonneg _),neg_mul,exp_neg,← div_eq_mul_inv,
    le_div_iff₀ (exp_pos _),mul_comm] at ht
  exact ht

end Tangential.PhaseJoint
