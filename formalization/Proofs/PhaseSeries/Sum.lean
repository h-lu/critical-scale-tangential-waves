module
public import Proofs.PhaseSeries.Localization

/-! Simultaneous smooth convergence of the cutoff series and every divided tail. -/
@[expose] public noncomputable section
namespace Tangential.PhaseSeries
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U : Set E} {f : E → ℝ} {x : E} {ζ : Line}
  {i j k m n : ℕ} {δ a C r R : ℝ}

variable {F : ℕ → E → ℝ} {ε : ℕ → ℝ}

def term (ζ : Line) (ε : ℕ → ℝ) (F : ℕ → E → ℝ) (m i : ℕ) :=
  if m ≤ i then atom ζ (ε i) (F i) (i-m) else 0

def tail (ζ : Line) (ε : ℕ → ℝ) (F : ℕ → E → ℝ) (m : ℕ) (z : ℝ × E) :=
  ∑' i, term ζ ε F m i z

structure Suitable (ζ : Line) (ε : ℕ → ℝ) (F : ℕ → E → ℝ) (U : Set E) : Prop where
  cutoff : Cutoff ζ (1/2) 1
  pos : ∀ i, 0 < ε i
  small : ∀ i, ε i ≤ budget i
  smooth : ∀ m, ContDiffOn ℝ ∞ (tail ζ ε F m) (univ ×ˢ U)

lemma smooth_sum (h : Cutoff ζ r R)
    (hs : ∀ i, ContDiff ℝ ∞ (F i))
    (he : ∀ᶠ i in atTop, demand ζ F i (ε i)) (m : ℕ) :
    ContDiff ℝ ∞ (tail ζ ε F m) := by
  apply contDiff_tsum_of_eventually (N:=⊤) (f:=term ζ ε F m) (v:=fun _ => budget)
  · intro i
    rw [term]
    split
    · exact atom_smooth h (hs i) _ _
    exact contDiff_const
  · exact fun _ _ => budget_sum
  intro k _
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [he,eventually_gt_atTop (k+m)] with i hi hi'
  rw [term,ite_eq_left (show m ≤ i by omega)]
  exact hi m (by omega) k (by omega)

theorem realize [FiniteDimensional ℝ E] (ho : IsOpen U)
    (h : Cutoff ζ (1/2) 1) (hf : ∀ i, ContDiffOn ℝ ∞ (F i) U)
    {A : ℕ → ℝ → Prop} (ha : ∀ i, ∀ᶠ δ in 𝓝[>] (0:ℝ), A i δ) :
    ∃ ε, Suitable ζ ε F U ∧ ∀ i, A i (ε i) := by
  obtain ⟨G,hg,hG⟩ := localize ho hf
  have ex (i : ℕ) : ∃ δ : ℝ, 0 < δ ∧ δ ≤ budget i ∧ A i δ ∧ ∀ j ≤ i, demand ζ (G j) i δ := by
    have hh : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ j ≤ i, demand ζ (G j) i δ :=
      (eventually_all_finite (finite_Iic i)).mpr fun j _ =>
        possible h i (hg j i).1 (hg j i).2
    exact ((show ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ from self_mem_nhdsWithin).and
      (((eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds (budget_pos i)))).and
        ((ha i).and hh))).exists
  choose ε hp hb ha' he using ex
  refine ⟨ε,⟨h,hp,hb,fun m z hz => ?_⟩,ha'⟩
  obtain ⟨j,hj⟩ := hG _ hz.2
  have hd := smooth_sum (ε:=ε) h (fun i => (hg j i).1)
    ((eventually_ge_atTop j).mono (fun i hi => he i j hi)) m
  refine (hd.contDiffAt.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [continuousAt_snd.eventually hj] with w hw
  apply tsum_congr
  intro i
  simp only [term]
  split
  · simp only [atom,hw]
  rfl

end Tangential.PhaseSeries
