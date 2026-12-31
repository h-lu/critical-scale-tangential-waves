module
public import Proofs.WaveJoint.Read

/-! Joint differentiation relative to the closed rim by a mean-value estimate in phase. -/
@[expose] public noncomputable section
namespace Tangential.WaveJoint
open Set Filter MeasureTheory Wall Wall.Flat
open scoped ContDiff Topology RealInnerProductSpace

variable {S O P : Set Pt} {c : Shear} {η ζ f u v F : Field} {z p : Pt} {α β t : ℝ}
    {n k i : ℕ} {a : SupField}

open WaveShift WaveParam WaveResidual
variable {Y₀ Y₁ Y₂ : ℝ → Field} {U Q : ℝ → SupField} {j₀ m : ℕ}

lemma phase_part (h : Phase O n Y₀) (hp : p ∈ rim O) (t : ℝ) :
    HasFDerivWithinAt (fun z : ℝ × Pt => Y₀ z.1 z.2 - Y₀ t z.2)
      (phaseDeriv Y₀ t p • ContinuousLinearMap.fst ℝ ℝ Pt) (box O) (t,p) := by
  rw [hasFDerivWithinAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  have he : ∀ᶠ z : ℝ × Pt in 𝓝[box O] (t,p),
      ‖phaseDeriv Y₀ z.1 z.2 - phaseDeriv Y₀ t p‖ ≤ ε := by
    filter_upwards [(h.next.base.continuousOn (t,p) ⟨mem_univ _,hp⟩).eventually
      (Metric.ball_mem_nhds _ hε)] with z hz
    rw [dist_eq_norm] at hz
    exact hz.le
  obtain ⟨δ,hδ,hb⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp he)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (t,p) hδ),
    self_mem_nhdsWithin] with z hz hZ
  rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff] at hz
  have hl (s) (hs : s ∈ Metric.ball t δ) :
      ‖phaseDeriv Y₀ s z.2 - phaseDeriv Y₀ t p‖ ≤ ε :=
    hb (y:=(s,z.2)) (Prod.dist_eq.trans_lt (max_lt (Metric.mem_ball.mp hs) hz.2))
      ⟨mem_univ _,hZ.2⟩
  let f := fun s => Y₀ s z.2 - phaseDeriv Y₀ t p * s
  have hf (s : ℝ) : HasDerivAt f (phaseDeriv Y₀ s z.2 - phaseDeriv Y₀ t p) s := by
    simpa only [mul_one,f,Pi.sub_def] using!
      (h.deriv hZ.2 s).sub ((hasDerivAt_id' s).const_mul (phaseDeriv Y₀ t p))
  have ht := (convex_ball t δ).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (hf s).hasDerivWithinAt) hl (Metric.mem_ball_self hδ) (Metric.mem_ball.mpr hz.1)
  have hh : ‖z.1-t‖ ≤ ‖z-(t,p)‖ := by rw [Prod.norm_def]; exact le_max_left _ _
  refine le_trans ?_ (ht.trans (mul_le_mul_of_nonneg_left hh hε.le))
  change ‖Y₀ z.1 z.2 - Y₀ t z.2 - (Y₀ t p - Y₀ t p) - phaseDeriv Y₀ t p * (z.1 - t)‖ ≤ _
  unfold f
  exact le_of_eq (congrArg norm (by ring))

def total (A B C : ℝ → Field) (z : ℝ × Pt) : ℝ × Pt →L[ℝ] ℝ :=
  (pairD (B z.1) (C z.1) z.2).comp (ContinuousLinearMap.snd ℝ ℝ Pt) +
    A z.1 z.2 • ContinuousLinearMap.fst ℝ ℝ Pt

lemma total_smooth (ha : Phase O n Y₀) (hb : Phase O n Y₁) (hc : Phase O n Y₂) :
    ContDiffOn ℝ n (total Y₀ Y₁ Y₂) (box O) :=
  ((((hb.base.smul (contDiffOn_const (c:=ContinuousLinearMap.fst ℝ ℝ ℝ))).add
    (hc.base.smul (contDiffOn_const (c:=ContinuousLinearMap.snd ℝ ℝ ℝ)))).clm_comp
      contDiffOn_const).add (ha.base.smul contDiffOn_const))

lemma Phase.cont (h : Phase O n Y₀) (t : ℝ) : ContinuousOn (Y₀ t) (rim O) :=
  h.base.continuousOn.comp (f:=fun p => (t,p)) (by fun_prop) (fun _ hp => ⟨mem_univ _,hp⟩)

lemma joint_deriv (hO : IsOpen O) (ha : Phase O n Y₀) (hb : Phase O n Y₁)
    (hc : Phase O n Y₂)
    (hx : ∀ s, W (side_open hO) (1,0) (Y₀ s) (Y₁ s))
    (hy : ∀ s, W (side_open hO) (0,1) (Y₀ s) (Y₂ s))
    (t : ℝ) (hp : p ∈ rim O) :
    HasFDerivWithinAt (Function.uncurry Y₀) (total (phaseDeriv Y₀) Y₁ Y₂ (t,p))
      (box O) (t,p) := by
  have he := rim_deriv (hO:=hO) (ha.cont t) (hb.cont t) (hc.cont t) (hx t) (hy t) hp
  have hi := he.comp (t,p) (hasFDerivAt_snd.hasFDerivWithinAt)
    (show MapsTo Prod.snd (box O) (rim O) from fun _ hz => hz.2)
  have hr := hi.add (phase_part ha hp t)
  convert hr using 1
  · ext z
    simp [Function.uncurry]
  · rfl

end Tangential.WaveJoint
