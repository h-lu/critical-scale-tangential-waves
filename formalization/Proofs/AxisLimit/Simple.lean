module
public import Proofs.AxisLimit.Turning

/-! Limits of axis directions through the zero or nonzero first-derivative cases. -/
@[expose] public noncomputable section
namespace Tangential.AxisLimit
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation MovingTest GrowingFlux Rates

variable {g R : ℕ → Field} {φ : Line} {a b d : ℝ}

lemma scaled_rapid {f : Field} (hf : SmoothRapid f) (r : ℝ) : SmoothRapid (r • f) :=
  smooth_product (f:=fun _ => r) (fun n => higher_const Unit r n) hf

lemma scaled_frame {f u : Field} (h : Frame f u) {r : ℝ} (hr : r ≠ 0) :
    Frame (r • f) u := by
  refine ⟨h.pos,h.unit,fun z => ?_⟩
  obtain ⟨c,hc,hh⟩ := h.aligned z
  refine ⟨r*c,fun s => by rw [Pi.smul_apply,smul_eq_mul,hc,mul_assoc],fun he => ?_⟩
  obtain ⟨j,hj,heq⟩ := hh ((mul_eq_zero.mp he).resolve_left hr)
  exact ⟨r*j,mul_ne_zero hr hj,fun s => by rw [dy_smul,Pi.smul_apply,smul_eq_mul,heq,mul_assoc]⟩

theorem simple (h : Mode φ) (hg : ∀ n, SmoothRapid (g n)) (hf : ∀ n, Frame (g n) (R n))
    (h₀ : Near g (a • φ)) (h₁ : Near (fun n => dy (g n)) (b • φ))
    (h₂ : Near (fun n => dy (dy (g n))) (d • φ)) (ha : a ≠ 0 ∨ b ≠ 0) :
    Limits R φ := by
  have hr (n) := of_atlas ((hf n).atlas (hg n))
  have hc (n) := (hr n).smooth.continuous
  by_cases hn : a ≠ 0
  · exact h.limits hn hc h₀.trace h₁.trace (Eventually.of_forall fun n =>
      ⟨good_of_rapid (hg n),hr n,(hf n).pos,(hf n).unit,(hf n).spans⟩)
  have hb := ha.resolve_left hn
  have ht := h₀.trace.val 0
  rw [not_ne_iff.mp hn,zero_smul,Pi.zero_apply] at ht
  obtain ⟨r,hl,he⟩ := turning hg ht h₁ (mul_ne_zero hb (h.pos _).ne')
  refine h.limits (b:=factor 1*d) hb hc (h₁.divided hl) ?_
    (he.mono fun n hn' => divided_axis (hf n) (hg n) hn')
  have hh := h₂.average hl 1
  rw [smul_smul] at hh
  simp only [divided,dy_average _ _ (h₁.reg _)]
  exact hh

end Tangential.AxisLimit

