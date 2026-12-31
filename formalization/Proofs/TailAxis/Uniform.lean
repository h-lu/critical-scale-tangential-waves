module
public import Proofs.TailAxis.Identify

/-! Uniform direction and derivative estimates for sections with small positive projection. -/
@[expose] public noncomputable section
namespace Tangential.TailAxis
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation AxisLimit Rates

open GrowingFlux
variable {c : Cells} {W R : ℕ → Field} {x : ℕ → ℝ}

lemma mode (hc : c.Lines) : AxisLimit.Mode c.φplus :=
  ⟨hc.upper_mode.1.decay hc.isUpper.confines,hc.upper_mode.2.2,hc.upper_mode.2.1⟩

lemma limits (hc : c.Lines) (hw : ∀ n, PositiveCell c.upper (W n))
    (he : ∀ n, EvenZ (W n)) (hr : ∀ n, UnitFrame (W n) (R n))
    (ha : Tendsto (fun n => P c (W n) (x n)) atTop (𝓝 0)) :
    ∃ a : ℕ → ℕ, StrictMono a ∧ Limits (fun n => shift (R (a n)) (x (a n))) c.φplus := by
  have hh := uniform_higher (z:=x) hc hw he 4
  obtain ⟨a,f,g,hs,hf,hg⟩ := extract_pair hc.mu_pos hh.1.1
  have hl := law (x:=x ∘ a) hc (fun n => hw (a n)) (ha.comp hs.tendsto_atTop) hf hg
  refine ⟨a,hs,profile (mode hc) ?_ ?_ (reindex hh a) (shape_smooth _ (P c g 0))
    (.inr (shape_simple hc.mu_pos _)) (fun s z => ?_)⟩
  · intro n
    simp only [Function.comp_apply,normalized,dy_smul]
    exact scaled_rapid (SmoothRapid.y ((hw _).shift _ |>.higher hc.isUpper)) _
  · intro n
    simp only [Function.comp_apply,normalized,dy_smul]
    exact scaled_frame ((hr _).shift ((hw _).smooth hc.isUpper) _).toFrame
      (inv_ne_zero (Tail.proj_pos hc (hw _) _).ne')
  rw [← identify hc hl hf s z]
  exact hf.seq _

theorem uniform (hc : c.Lines) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ W R, PositiveCell c.upper W → EvenZ W → UnitFrame W R →
      ∀ z, P c W z ≤ δ → size (R - liftLine c.φplus) z < ε ∧ size (dy R) z < ε := by
  by_contra! hn
  obtain ⟨v,_,hv,ht⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  choose W R hw he hr z hz hk using fun n => hn (v n) (hv n)
  have ha : Tendsto (fun n => P c (W n) (z n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun n => (Tail.proj_pos hc (hw n) _).le) hz
  obtain ⟨a,_,hu,hd⟩ := limits hc hw he hr ha
  obtain ⟨n,h₁,h₂⟩ := ((hu.eventually (gt_mem_nhds hε)).and
    (hd.eventually (gt_mem_nhds hε))).exists
  have hh := at_shift ((hr (a n)).smooth.differentiable (by simp)) c.φplus (z (a n))
  exact (hk (a n) (hh.1.symm.trans_lt h₁)).not_gt (hh.2.symm.trans_lt h₂)

lemma peak_proj (hc : c.Lines) {W : Field} (hw : PositiveCell c.upper W) (z : ℝ) :
    P c W z ≤ W (0,z) * (∫ s, c.φplus s) := by
  have hi := Tail.mode_int hc hc.upper_mode.1
  rw [← integral_const_mul]
  exact integral_mono (((hw.normal_decay hc.isUpper).prod (mode hc).decay).slice z)
    (hi.const_mul _) (fun s => mul_le_mul_of_nonneg_right
      (hw.le_axis hc.isUpper s z) (hc.upper_mode.2.2 s).le)

end Tangential.TailAxis

