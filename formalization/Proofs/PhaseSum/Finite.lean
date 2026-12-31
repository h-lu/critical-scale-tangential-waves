module
public import Proofs.PhaseSum.Choice

/-! Local finiteness for positive parameter and algebraic identities that do not require spatial regularity. -/
@[expose] public noncomputable section
namespace Tangential.PhaseSum
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PhaseSeries

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U : Set E} {σ : E → ℝ} {F : ℕ → E → ℝ} {x : E}
  {ζ v : Line} {ε : ℕ → ℝ} {i j k m n : ℕ} {δ a C r t : ℝ}

def series (ζ : Line) (ε : ℕ → ℝ) (F : ℕ → E → ℝ) (m : ℕ) (t : ℝ) (x : E) :=
  tail ζ ε F m (t,x)

namespace Radii
variable (h : Radii ζ ε)
include h

lemma tends : Tendsto ε atTop (𝓝 0) :=
  squeeze_zero (fun n => (h.pos n).le) h.small budget_sum.tendsto_atTop_zero

section
omit [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma finite (F : ℕ → E → ℝ) (m : ℕ) (ht : 0 < t) :
    ∃ N, ∀ᶠ r in 𝓝 t, ∀ x, series ζ ε F m r x =
      ∑ i ∈ Finset.range N, piece ζ ε m i r * F i x := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h.tends.eventually (ge_mem_nhds (half_pos ht)))
  refine ⟨N,?_⟩
  filter_upwards [le_mem_nhds (half_lt_self ht)] with r hr x
  have idn (i : ℕ) : term ζ ε F m i (r,x) = piece ζ ε m i r * F i x := by
    unfold term piece
    split
    · rfl
    simp
  rw [series,tail,tsum_eq_sum (s:=Finset.range N)]
  · exact Finset.sum_congr rfl fun i _ => idn i
  intro i hi
  have hl := (hN i (le_of_not_gt (by simpa using hi))).trans hr
  have hz := vanishes h.cut (a:=r/ε i) (by
    rw [abs_div,abs_of_pos (h.pos i),one_le_div (h.pos i)]
    exact hl.trans (le_abs_self _))
  unfold term
  split
  · simp [atom,hz]
  rfl

lemma fixed (F : ℕ → E → ℝ) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ x, (∀ i, F (i+1) x = 0) → series ζ ε F 0 t x = F 0 x := by
  have hd : ContinuousAt (fun t : ℝ => |t/ε 0|) 0 := by fun_prop
  filter_upwards [hd.eventually (ge_mem_nhds (a:=(1/2:ℝ)) (by norm_num))]
    with t ht x hx
  rw [series,tail,tsum_eq_single 0]
  · simp [term,atom,h.cut.2.1 _ ht]
  rintro (_|i) hi
  · exact (hi rfl).elim
  simp [term,atom,hx]

omit h in
lemma periodic {d : E → E} (hp : ∀ i x, F i (d x) = F i x) (t : ℝ) (x : E) :
    series ζ ε F 0 t (d x) = series ζ ε F 0 t x := by
  simp [series,tail,term,atom,hp]

end

/-- The expansion identity from PhaseSeries uses only the scalar radii and cutoff.
No smoothness on a common spatial neighbourhood is required in this lemma. -/
lemma expansion (F : ℕ → E → ℝ) (m : ℕ) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ x, series ζ ε F 0 t x =
      (∑ i ∈ Finset.range m, t^i * F i x) + t^m * series ζ ε F m t x := by
  have hs : Suitable ζ ε F ∅ := ⟨h.cut,h.pos,h.small,by simp⟩
  exact hs.expansion m

lemma smooth (hf : ∀ i, ContDiffAt ℝ ∞ (F i) x) (m : ℕ) (ht : 0 < t) :
    ContDiffAt ℝ ∞ (fun z : ℝ × E => series ζ ε F m z.1 z.2) (t,x) := by
  obtain ⟨N,hN⟩ := h.finite F m ht
  have hh : ContDiffAt ℝ ∞ (fun z : ℝ × E =>
      ∑ i ∈ Finset.range N, piece ζ ε m i z.1 * F i z.2) (t,x) :=
    ContDiffAt.sum fun i _ => ((piece_smooth h.cut ε m i).contDiffAt.comp _
      contDiffAt_fst).mul ((hf i).comp _ contDiffAt_snd)
  refine hh.congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_fst.eventually hN] with z hz
  exact hz z.2

end Radii

end Tangential.PhaseSum
