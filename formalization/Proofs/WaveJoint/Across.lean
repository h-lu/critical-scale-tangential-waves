module
public import Proofs.WaveJoint.Phase

/-! A mixed regularity class for arbitrary phase and horizontal derivatives. -/
@[expose] public noncomputable section
namespace Tangential.WaveJoint
open Set Filter MeasureTheory Wall Wall.Flat
open scoped ContDiff Topology RealInnerProductSpace

variable {S O P : Set Pt} {c : Shear} {η ζ f u v F : Field} {z p : Pt} {α β t : ℝ}
    {n k i : ℕ} {a : SupField}

open WaveShift WaveParam WaveResidual
variable {Y₀ Y₁ Y₂ : ℝ → Field} {U Q : ℝ → SupField} {j₀ m : ℕ}

def hor (i : ℕ) (Y : ℝ → Field) (s : ℝ) : Field := dx^[i] (Y s)

structure Across (O : Set Pt) (n : ℕ) (Y : ℝ → Field) : Prop where
  space : ∀ s, Horizontal O 0 (Y s)
  phase : ∀ i, Phase O n (hor i Y)

namespace Across
lemma base (h : Across O n Y₀) : Phase O n Y₀ := h.phase 0
lemma next (h : Across O n Y₀) : Across O n (fun t => dx (Y₀ t)) :=
  ⟨fun s => (h.space s).next,fun i => h.phase (i+1)⟩
lemma slice (h : Across O n Y₀) (i : ℕ) (t : ℝ) : Horizontal O 0 (hor i Y₀ t) := by
  intro m
  rw [hor,← Function.iterate_add_apply]
  exact h.space t _

lemma add (h : Across O n Y₀) (k : Across O n Y₁) (hO : IsOpen O) :
    Across O n (fun t => Y₀ t + Y₁ t) :=
  ⟨fun t => (h.space t).add (k.space t) hO,fun i =>
    ((h.phase i).add (k.phase i)).congr fun t =>
      dx_sum hO (fun l _ => (h.space t l).2) (fun l _ => (k.space t l).2) i le_rfl⟩

lemma mul (h : Across O n Y₀) (k : Across O n Y₁) (hO : IsOpen O) :
    Across O n (fun t => Y₀ t * Y₁ t) := by
  refine ⟨fun t => (h.space t).mul (k.space t) hO,fun i => ?_⟩
  induction i generalizing Y₀ Y₁ with
  | zero => exact h.base.mul k.base
  | succ i ih =>
    apply ((ih h.next k).add (ih h k.next)).congr
    intro t
    have he : EqOn (dx (Y₀ t * Y₁ t)) (dx (Y₀ t) * Y₁ t + Y₀ t * dx (Y₁ t)) (rim O) :=
      fun p hp => (((h.space t).base.2.deriv hp).mul ((k.space t).base.2.deriv hp)).deriv
    exact (iterate_eq hO he i).trans (dx_sum hO
      (fun l _ => ((h.space t).next.mul (k.space t) hO l).2)
      (fun l _ => ((h.space t).mul (k.space t).next hO l).2) i le_rfl)

lemma fixed (hO : IsOpen O) (hf : ContDiffOn ℝ ∞ f (rim O)) :
    Across O n (fun _ => f) := by
  refine ⟨fun _ => horiz_of_smooth hO hf,fun i => ⟨fun _ _ => contDiff_const,fun l => ?_⟩⟩
  cases l with
  | zero =>
    rw [phase_zero]
    exact ((horiz_of_smooth (n:=n) hO hf i).1.comp contDiffOn_snd
      (show MapsTo Prod.snd (box O) (rim O) from fun _ hp => hp.2))
  | succ l =>
    refine (contDiffOn_const (c:=(0:ℝ))).congr ?_
    rintro ⟨t,p⟩ _
    simp [phaseJet,hor,iteratedDeriv_const]

lemma sub (h : Across O n Y₀) (k : Across O n Y₁) (hO : IsOpen O) :
    Across O n (fun t => Y₀ t - Y₁ t) := by
  have hc : Across O n (fun _ => (-1 : Field)) :=
    fixed hO (contDiffOn_const (c:=(-1:ℝ)))
  simpa only [neg_one_mul,sub_eq_add_neg] using h.add (hc.mul k hO) hO

lemma joint (hO : IsOpen O) (hs : Joint Y₀) : Across O n Y₀ := by
  have hh (i) : Joint (hor i Y₀) := by
    induction i with
    | zero => exact hs
    | succ i ih =>
      rw [show hor (i+1) Y₀ = (fun t => dx (hor i Y₀ t)) from funext fun _ =>
        Function.iterate_succ_apply' ..]
      exact ih.first
  have hi {Z : ℝ → Field} (hz : Joint Z) (i) : Joint (phaseJet Z i) := by
    induction i generalizing Z with
    | zero => rwa [phase_zero]
    | succ i ih => rw [phase_next]; exact ih hz.next
  exact ⟨fun t => horiz_of_smooth hO (hs.at_phase t).contDiffOn,fun i =>
    ⟨fun p _ => (hh i).at_point p,fun l =>
      (ContDiff.of_le (hi (hh i) l) (by simp)).contDiffOn⟩⟩
end Across

end Tangential.WaveJoint
