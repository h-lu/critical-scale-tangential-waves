module
public import Proofs.PhaseTrace.Lift

/-! Uniform estimates for every coefficient and exact divided upper-state remainder. -/
@[expose] public noncomputable section
namespace Tangential.PhaseTrace
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PhasePath PhaseUpper PhaseBuild PhaseBound PhaseWindow PhaseMetric
open Wall.Expansion hiding Growth Data

variable {g : Geometry} {c : Cells} {A : ℝ → Field}
  {I ρ y s t a : ℝ} {q : KPoint} {x : WPoint} {Z : Pt} {n m : ℕ}
  {F G J : ℝ → Profile} {K L : ℝ → Speed} {p : Point} {k : Point → ℝ}

variable {D : Domain WPoint} {ζ : Line} {r R : ℝ}

variable {T S : ℝ → Field} {f : Field} {δ : ℝ}

lemma on_channel (h : All δ T) : Moderate (channel δ) 0 (plane T) := by
  intro m
  refine from_plane ((h m).map ?_)
  intro F hf
  obtain ⟨C,hC,N,hb⟩ := hf.order
  exact ⟨C,hC,N,hb.mono fun t ht x hx => ht (project x) hx⟩

lemma first_bounds (h : All δ T) (hd : 0 < δ) (hf : First T f) (I : ℝ) (m : ℕ) :
    Rates.Higher (PolyBound (PhaseMetric.strip I)) m (fun _ => f) := by
  induction m generalizing T f with
  | zero =>
    obtain ⟨C,hC,N,hb⟩ := (h.series.tail hd hf).1
    exact ⟨fun _ => h.smooth hd hf,C,hC,N,Eventually.of_forall fun t x _ => hb (project x)⟩
  | succ m ih =>
    obtain ⟨_,hx,hy⟩ := h.next hd hf
    exact ⟨ih h hf,ih h.x hx,ih h.y hy⟩

lemma coefficient (h : All δ T) (hd : 0 < δ) (I : ℝ) (n : ℕ) :
    Moderate (PhaseMetric.strip I) 0 (plane fun _ => term T n) :=
  fun m => from_plane (first_bounds (h.rest hd n) hd ((h.rest hd n).first hd) I m)

lemma cut_channel (T : ℝ → Field) (hd : 0 < δ) (hz : Cutoff ζ 1 2)
    (I : ℝ) : Supported (PhaseMetric.strip I) (channel δ) (mask ζ * plane T) := by
  have hl : Tendsto (fun t : ℝ => √t*2) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((continuous_sqrt.tendsto 0).mul_const 2).mono_left
      (nhdsWithin_le_nhds (s:=Ioi 0))
  filter_upwards [Wall.Jet.small_one,hl.eventually (ge_mem_nhds hd)] with t ht hh x _ hx
  have ha : 2 < |√t*x.2.2.1| := by
    by_contra! hn
    apply hx
    change t * |x.2.2.1| ≤ δ
    rw [abs_mul,abs_of_nonneg (sqrt_nonneg _)] at hn
    have hs := mul_le_mul_of_nonneg_left hn (sqrt_nonneg t)
    rw [← mul_assoc,mul_self_sqrt ht.1.le] at hs
    exact hs.trans hh
  filter_upwards [mask_outside hz ha] with y hy
  simp [hy]

lemma masked (h : All δ T) (hd : 0 < δ) (hz : Cutoff ζ 1 2) (I : ℝ) :
    Moderate (PhaseMetric.strip I) 0 (mask ζ * plane T) :=
  ((mask_bound hz _).moderate.mul (on_channel h)).extend rfl (cut_channel T hd hz I)

end Tangential.PhaseTrace
