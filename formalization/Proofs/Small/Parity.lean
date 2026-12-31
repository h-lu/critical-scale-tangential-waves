module
public import Proofs.Small.Represent

/-! The two symmetry classes in the amplitude equations. Orthogonality
is proved for actual representatives on the full period. -/
@[expose] public noncomputable section
namespace Tangential.Small
open Galerkin MeasureTheory Real

structure Grade (s : ℝ) (u : Field) : Prop where
  normal : Data.Even u
  axial : EvenZ u
  half : shift u π = s • u

variable {s t : ℝ} {u v : Field} {f : Line} {j : ℤ}

lemma Grade.add (h : Grade s u) (g : Grade s v) : Grade s (u+v) :=
  ⟨fun a b => congrArg₂ (·+·) (h.normal a b) (g.normal a b),
   fun a b => congrArg₂ (·+·) (h.axial a b) (g.axial a b),
   (congrArg₂ (·+·) h.half g.half).trans (smul_add ..).symm⟩

lemma Grade.smul (h : Grade s u) (r : ℝ) : Grade s (r • u) :=
  ⟨fun a b => congrArg (r*·) (h.normal a b),fun a b => congrArg (r*·) (h.axial a b),
   (congrArg (r • ·) h.half).trans (smul_comm ..)⟩

lemma Grade.sub (h : Grade s u) (g : Grade s v) : Grade s (u-v) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using h.add (g.smul (-1))

lemma Grade.mul (h : Grade s u) (g : Grade t v) : Grade (s*t) (u*v) := by
  refine ⟨fun a b => congrArg₂ (·*·) (h.normal a b) (g.normal a b),
    fun a b => congrArg₂ (·*·) (h.axial a b) (g.axial a b),?_⟩
  change shift u π * shift v π = _
  rw [h.half,g.half]
  ext; simp only [Pi.mul_apply,Pi.smul_apply,smul_eq_mul]; ring

def mirrorX (u : Field) : Field := fun p => u (-p.1,p.2)
lemma pair_mirror (T : ℝ) (u v : Field) :
    pair (some T) (mirrorX u) (mirrorX v) = pair (some T) u v := by
  let e : Pt ≃ᵐ Pt := (MeasurableEquiv.neg ℝ).prodCongr (MeasurableEquiv.refl ℝ)
  have he : MeasurePreserving e volume volume :=
    (Measure.measurePreserving_neg (volume:Measure ℝ)).prod (MeasurePreserving.id (volume:Measure ℝ))
  exact he.setIntegral_preimage_emb e.measurableEmbedding (u*v) (region (some T))

lemma Grade.odd (h : Grade s u) (hf : Function.Odd f) (j : ℤ) :
    pair (some tau) u (mode tau f j) = 0 := by
  have hh := pair_mirror tau u (mode tau f j)
  rw [show mirrorX u = u from funext fun p => h.normal p.1 p.2,
    show mirrorX (mode tau f j) = (-1:ℝ) • mode tau f j by
      ext p; simp [mirrorX,mode,tensor,hf p.1],pair_smul_right] at hh
  linarith only [hh]

lemma Grade.sine (h : Grade s u) (hu : Period u tau) (f : Line) (hj : j < 0) :
    pair (some tau) u (mode tau f j) = 0 := by
  have hh := pair_reverse hu (mode_period tau_pos f j)
  rw [show stretch (-1) u = u by
    ext p; simp only [stretch_apply,neg_one_mul,h.axial p.1 p.2],
    show stretch (-1) (mode tau f j) = (-1:ℝ) • mode tau f j by
      ext p; simp [stretch_apply,mode,tensor,Angle.q,Angle.raw,hj.not_ge,Angle.s,
        Real.sin_neg,mul_neg,neg_div],pair_smul_right] at hh
  linarith only [hh]

lemma freq_tau (j : ℤ) : Angle.freq tau j = j := by
  rw [Angle.freq,mul_comm,mul_div_cancel_right₀ _ tau_pos.ne']

lemma Grade.mismatch (h : Grade s u) (hu : Period u tau) (hm : L2Cell (some tau) u)
    (hv : L2Cell (some tau) (mode tau f j)) (hs : s*t ≠ 1)
    (he : shift (mode tau f j) π = t • mode tau f j) :
    pair (some tau) u (mode tau f j) = 0 := by
  have hh := pair_rotate ⟨tau_pos,hu⟩ (mode_period tau_pos f j) hm hv π
  rw [h.half,he,pair_smul,pair_smul_right,← mul_assoc] at hh
  by_contra hn
  exact hs ((mul_eq_right₀ hn).mp hh)

lemma shift_zero (f : Line) : shift (mode tau f 0) π = (1:ℝ) • mode tau f 0 := by
  ext p
  simp [shift,mode,tensor,Angle.q,Angle.raw,Angle.c,freq_tau]
lemma shift_one (f : Line) : shift (mode tau f 1) π = (-1:ℝ) • mode tau f 1 := by
  ext p
  simp [shift,mode,tensor,Angle.q,Angle.raw,Angle.c,freq_tau,cos_add_pi,neg_div]

end Tangential.Small
