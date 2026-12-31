module
public import Proofs.SectionJets.Average

/-! Uniform bounds and trace convergence through ordinary and simple turning sections. -/
@[expose] public noncomputable section
namespace Tangential.SectionJets
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation GrowingFlux AxisLimit Rates

open MovingTest

variable {F G R : ℕ → Field} {φ p : Line} {a ν : ℝ}

def Converges (R : ℕ → Field) (φ : Line) :=
  EstimateAt atTop 1 R ∧ Trace R φ

lemma recover (h : Mode φ) (ha : a ≠ 0)
    (hf : ∀ n, SmoothRapid (F n)) (hr : ∀ n, Frame (F n) (R n))
    (hg : ∀ n, SmoothRapid (G n)) (hj : EstimateAt atTop 1 G)
    (ht : Trace G (a • φ)) (he : ∀ᶠ n in atTop, Axis (G n) (R n)) : Converges R φ := by
  have hs n := ((hr n).atlas (hf n)).smooth
  refine ⟨?_,h.recover ha (fun n => (hs n).continuous) ht he⟩
  have hp := abs_pos.mpr ha
  refine hj.normalize one_pos hg hs (half_pos hp)
    ((ht.mode h.unit).eventually (le_mem_nhds (half_lt_self hp))) ?_
  have hn : (a • φ) 0 ≠ 0 := mul_ne_zero ha (h.pos _).ne'
  filter_upwards [he,(ht.val 0).eventually (isOpen_ne.mem_nhds hn)] with n hh hh'
  exact ((hr n).chart (hg n) hh.spans hh').2

theorem through (h : Mode φ) (hf : ∀ n, SmoothRapid (F n))
    (hr : ∀ n, Frame (F n) (R n)) (hb : ∀ k, Higher (Tilted ν) k F)
    (h₀ : Near F (a • φ))
    (h₁ : a = 0 → ∃ b : ℝ, b ≠ 0 ∧ Near (fun n => dy (F n)) (b • φ)) :
    Converges R φ := by
  by_cases ha : a ≠ 0
  · exact recover h ha hf hr hf (central hb) h₀.trace (Eventually.of_forall fun n =>
      ⟨good_of_rapid (hf n),of_atlas ((hr n).atlas (hf n)),(hr n).pos,(hr n).unit,(hr n).spans⟩)
  obtain ⟨b,hb',h₁⟩ := h₁ (not_ne_iff.mp ha)
  have ht := h₀.trace.val 0
  rw [not_ne_iff.mp ha,zero_smul,Pi.zero_apply] at ht
  obtain ⟨r,hl,he⟩ := turning hf ht h₁ (mul_ne_zero hb' (h.pos _).ne')
  exact recover h hb' hf hr (fun n => (hf n).divided (r n)) (divided_central hl hb)
    (h₁.divided hl) (he.mono fun n hn => divided_axis (hr n) (hf n) hn)

theorem profile (h : Mode φ) (hf : ∀ n, SmoothRapid (dy (F n)))
    (hr : ∀ n, Frame (dy (F n)) (R n)) (hb : ∀ k, Higher (Tilted ν) k F)
    (hp : ContDiff ℝ ∞ p) (ha : deriv p 0 ≠ 0 ∨ deriv (deriv p) 0 ≠ 0)
    (hl : ∀ s z, Tendsto (fun n => F n (s,z)) atTop (𝓝 (p z*φ s))) :
    Converges R φ := by
  have h1 := derive (hb 2) (hp.differentiable (by simp)) hl
  refine through (a:=deriv p 0) h hf hr (fun k => (hb (k+1)).2.2)
    (near (hb 2).2.2 (fun s => h1 s 0)) (fun he => ⟨deriv (deriv p) 0,
      ha.resolve_left (not_ne_iff.mpr he),?_⟩)
  have h2 := derive (hb 3).2.2 ((contDiff_infty_iff_deriv.mp hp).2.differentiable (by simp)) h1
  exact near (hb 3).2.2.2.2 (fun s => h2 s 0)

end Tangential.SectionJets
