module
public import Proofs.WaveJoint.Weak

/-! Joint derivative induction using the two weak spatial identities. -/
@[expose] public noncomputable section
namespace Tangential.WaveJoint
open Set Filter MeasureTheory Wall Wall.Flat
open scoped ContDiff Topology RealInnerProductSpace

variable {S O P : Set Pt} {c : Shear} {η ζ f u v F : Field} {z p : Pt} {α β t : ℝ}
    {n k i : ℕ} {a : SupField}

open WaveShift WaveParam WaveResidual
variable {Y₀ Y₁ Y₂ : ℝ → Field} {U Q : ℝ → SupField} {j₀ m : ℕ}

lemma phase_gain (hO : IsOpen O) (ha : Phase O n Y₀) (hb : Phase O n Y₁)
    (hc : Phase O n Y₂)
    (hx : ∀ s, W (side_open hO) (1,0) (Y₀ s) (Y₁ s))
    (hy : ∀ s, W (side_open hO) (0,1) (Y₀ s) (Y₂ s)) :
    Phase O (n+1) Y₀ := by
  refine ⟨ha.smooth,fun i => ?_⟩
  induction i generalizing Y₀ Y₁ Y₂ with
  | zero =>
    have hu : UniqueDiffOn ℝ (box O) := uniqueDiffOn_univ.prod (unique_rim hO)
    have hd (z : ℝ × Pt) (hz : z ∈ box O) :=
      joint_deriv hO ha hb hc hx hy z.1 hz.2
    rw [phase_zero,Nat.cast_succ,contDiffOn_succ_iff_fderivWithin hu]
    exact ⟨fun z hz => (hd z hz).differentiableWithinAt,by simp,
      (total_smooth ha.next hb hc).congr (fun z hz => (hd z hz).fderivWithin (hu z hz))⟩
  | succ i ih =>
    rw [phase_next]
    exact ih ha.next hb.next hc.next (weak_phase hO ha hb hx) (weak_phase hO ha hc hy)

lemma Across.increase (hO : IsOpen O) (h : Across O n Y₀) (k : Across O n Y₁)
    (hy : ∀ t, W (side_open hO) (0,1) (Y₀ t) (Y₁ t)) : Across O (n+1) Y₀ := by
  refine ⟨h.space,fun i => ?_⟩
  induction i generalizing Y₀ Y₁ with
  | zero => exact phase_gain hO h.base h.next.base k.base (fun s => (h.space s).weak hO) hy
  | succ i ih =>
    exact ih h.next k.next (fun s =>
      weak_commute ((h.space s).weak hO) ((k.space s).weak hO) (hy s))

lemma Across.vertical (hO : IsOpen O) (h : Across O n Y₀) (k : Across O n Y₁)
    (hf : ContDiffOn ℝ ∞ f (rim O)) :
    Across O n (fun t => Flat.vertical f (Y₀ t) (Y₁ t)) := by
  have hi : ContDiffOn ℝ ∞ (1+f*f)⁻¹ (rim O) := by
    apply ((contDiffOn_const (c:=(1:ℝ))).add (hf.mul hf)).inv
    intro p _
    change 1+f p*f p ≠ 0
    nlinarith [sq_nonneg (f p)]
  exact (k.add ((fixed hO hf).mul h.next hO) hO).mul (fixed hO hi) hO

lemma Across.along (hO : IsOpen O) (h : Across O n Y₀) (k : Across O n Y₁)
    (hf : ContDiffOn ℝ ∞ f (rim O)) :
    Across O n (fun t => Flat.along f (Y₀ t) (Y₁ t)) :=
  h.next.sub ((Across.fixed hO hf).mul (h.vertical hO k hf) hO) hO

lemma upgrade (hO : IsOpen O) (hU : ∀ n, WaveShift.Uniform n U)
    (hQ : ∀ n, WaveShift.Uniform n Q)
    (hF : Joint Y₀) (hu : ContDiffOn ℝ ∞ u (rim O)) (hv : ContDiffOn ℝ ∞ v (rim O))
    (h : ∀ t, FirstOrder O hO f (U t) (Q t) (shiftedPoly (Y₀ t) u v)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × Pt => U z.1 z.2) (box O) := by
  suffices ∀ n, Across O n (fun t => (U t : Field)) ∧ Across O n (fun t => (Q t : Field))
    from contDiffOn_infty.mpr fun n => (this n).1.base.base
  intro n
  induction n with
  | zero => exact ⟨across_of_uniform hU,across_of_uniform hQ⟩
  | succ n ih =>
    obtain ⟨ha,hb⟩ := ih
    have hf := (h 0).coeff
    have hs : Across O n (fun t => shiftedPoly (Y₀ t) u v (U t)) :=
      (((Across.joint hO hF).add ((Across.fixed hO hu).mul ha hO) hO).add
        ((Across.fixed hO hv).mul (ha.mul ha hO) hO) hO).add ha hO
    exact ⟨ha.increase hO (ha.vertical hO hb hf) (fun t => (h t).wf),
      hb.increase hO ((ha.sub hs hO).sub (ha.along hO hb hf).next hO) (fun t => (h t).wg)⟩

end Tangential.WaveJoint
