module
public import Proofs.Direction.Unique
public import Proofs.Weak.Belt

/-! Global decay of the positive unit direction for a periodic wave. -/
@[expose] public noncomputable section
namespace Tangential.Deformation
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Rates


variable {V : Line} {W f R : Field} {T : ℝ}

lemma simple_center (hV : IsUpper V) (h : WaveOrPulse V W) : Simple (dy W) 0 :=
  Or.inr ⟨(h.even hV).dy_zero (h.positive.1.1.differentiable (by decide)),
    Signed.of_neg (fun s => neg_pos.mp (h.crest_pos hV s))⟩

lemma simple_wave (hV : IsUpper V) (h : Wave V W T) (z : ℝ) : Simple (dy W) z := by
  have hd := (h.1.smooth hV).differentiable (by simp)
  have hp := h.2.2.1.dy hd
  have hp' := hp.dy ((dy_smooth (h.1.smooth hV)).differentiable (by simp))
  have per : Function.Periodic (Simple (dy W)) T := by
    intro u
    have e (s) : dy W (s,u+T) = dy W (s,u) := hp.fiber s u
    have d (s) : dy (dy W) (s,u+T) = dy (dy W) (s,u) := hp'.fiber s u
    simp only [Simple,Signed,e,d]
  obtain ⟨y,hy,he⟩ := per.exists_mem_Ico h.2.1 z (-(T/2))
  rw [he]
  rcases lt_or_eq_of_le hy.1 with h1|h1
  · rcases lt_trichotomy y 0 with hn|rfl|hp
    · apply Or.inl
      apply Signed.of_pos
      intro s
      have e := h.2.2.2.1.odd hd s y
      have hh := h.2.2.2.2 s (-y) ⟨neg_pos.mpr hn,by linarith⟩
      linarith only [hh,e]
    · exact simple_center hV (Or.inl ⟨T,h⟩)
    · exact Or.inl (Signed.of_neg (fun s => h.2.2.2.2 s y ⟨hp,by linarith [hy.2]⟩))
  · rw [← per y,← h1,show -(T/2) + T = T/2 by ring]
    exact Or.inr ⟨h.dy_half,Signed.of_pos (h.trough_pos hV)⟩

lemma Atlas.periodic (h : Atlas R) (hp : Period R T) (ht : 0 < T) : DecayOn univ R := by
  intro i j
  obtain ⟨C,hC,b⟩ := h.decay (isCompact_Icc (a := 0) (b := T)) i j
  refine ⟨C,hC,fun s z _ => ?_⟩
  obtain ⟨y,hy,he⟩ := ((mixed_period h.smooth hp i j).fiber s).exists_mem_Ico ht z 0
  exact (congrArg (abs ·) he).trans_le (b s y ⟨hy.1,by linarith [hy.2]⟩)

structure UnitFrame (W R : Field) : Prop extends Frame (dy W) R where
  smooth : ContDiff ℝ ∞ R
  decay : DecayOn univ R

lemma unit_wave (hV : IsUpper V) (h : Wave V W T) : ∃ R, UnitFrame W R := by
  have hf : SmoothRapid W := h.1.higher hV
  obtain ⟨R,hr⟩ := frame_exists hf.y (simple_wave hV h)
  have ha := hr.atlas hf.y
  have hp := h.2.2.1.dy (hf.smooth.differentiable (by simp))
  exact ⟨R,hr,ha.smooth,ha.periodic (hr.period hf.y.smooth hp) h.2.1⟩

lemma UnitFrame.shift (h : UnitFrame W R) (hw : ContDiff ℝ ∞ W) (a : ℝ) :
    UnitFrame (Tangential.shift W a) (Tangential.shift R a) := by
  refine ⟨?_,smooth_shift h.smooth a,h.decay.shift h.smooth a⟩
  rw [dy_shift (hw.differentiable (by simp))]
  exact h.toFrame.shift (dy_smooth hw) a

end Tangential.Deformation

