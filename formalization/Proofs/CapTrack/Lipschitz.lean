module
public import Proofs.CapTrack.Basic

/-! Lipschitz dependence of the angular rate and profile throughout the closed action disk. -/
@[expose] public noncomputable section
namespace Tangential.CapTrack
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild PhasePath PhaseOrbit PhaseDisk PhaseGraph CylPath CapOrbit

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {p q : PhasePath.Point} {α β K D B C e R L ε I₁ : ℝ} {u v f w F G : Field}
    {X Y z : Pt} {i j k m : ℕ} {z₀ : ℝ → Pt} {T J η θ : ℝ}

def RateBound (d : Built g c A I₀) (h L : ℝ) :=
  ∀ y, ∀ I ∈ Icc 0 I₀, ∀ J ∈ Icc 0 I₀,
    |d.approx.freq h y I - d.approx.freq h y J| ≤ L*|I-J|

lemma rate_bound (d : Built g c A I₀) :
    ∃ L > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), RateBound d h L := by
  obtain ⟨a,L,ha,hL,hb⟩ := d.margins
  refine ⟨L,hL,?_⟩
  filter_upwards [hb,d.valid] with h hh hv y I hi J hj
  have hm (s) (hs : s ∈ Icc 0 I₀) : (1,y,s) ∈ kRange I₀ := ⟨right_mem_Icc.mpr zero_le_one,hs⟩
  rw [← Real.norm_eq_abs,← Real.norm_eq_abs]
  apply (convex_Icc (𝕜:=ℝ) (0:ℝ) I₀).norm_image_sub_le_of_norm_deriv_le
    (f:=d.approx.freq h y) _ _ hj hi
  · intro s hs
    exact ((d.speed.smooth 0 hv.1 (hm _ hs)).comp s
      (f:=fun x => (1,y,x)) (by fun_prop)).differentiableAt (by simp)
  intro s hs
  obtain ⟨h₁,h₂⟩ := (hh _ (hm s hs)).2
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨h₁,h₂.trans (by linarith)⟩

def ProfileBound (d : Built g c A I₀) (h L : ℝ) :=
  ∀ y s X Y, action X ≤ I₀ → action Y ≤ I₀ →
    |d.W h (1,y,s,X) - d.W h (1,y,s,Y)| ≤ L * ‖X-Y‖

lemma profile_bound (d : Built g c A I₀) :
    ∃ L > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ProfileBound d h L := by
  obtain ⟨L,hL,hl⟩ := (PhaseWindow.actualW d).estimate 1 0
  refine ⟨L,hL,?_⟩
  filter_upwards [hl,d.valid] with h ht hv y s X Y hx hy
  let φ := fun z => d.W h (1,y,s,z)
  have hm (z : Pt) (hz : action z ≤ I₀) : (1,y,s,z) ∈ wRange I₀ :=
    ⟨right_mem_Icc.mpr zero_le_one,hz⟩
  have hd (z : Pt) (hz : action z ≤ I₀) : DifferentiableAt ℝ (d.W h) (1,y,s,z) :=
    (d.profile.smooth 0 hv.1 (hm _ hz)).differentiableAt (by simp)
  have he (z : Pt) (hz : action z ≤ I₀) : DifferentiableAt ℝ φ z :=
    (hd z hz).comp z (f:=fun w => (1,y,s,w)) (by fun_prop)
  rw [← Real.norm_eq_abs]
  refine (CapProject.convex_disk I₀).norm_image_sub_le_of_norm_fderiv_le
    (f:=φ) (𝕜:=ℝ) he ?_ hy hx
  intro z hz
  apply ContinuousLinearMap.opNorm_le_bound _ hL.le
  intro v
  have ha : HasDerivAt (fun t : ℝ => (1,y,s,z + t • v)) (PhaseWindow.axis v) 0 :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk
      ((hasDerivAt_const _ _).prodMk (by simpa using
        ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add z)))
  have hb : DifferentiableAt ℝ (d.W h) (1,y,s,z + (0:ℝ) • v) := by simpa using hd z hz
  have hc := hb.hasFDerivAt.comp_hasDerivAt 0 ha
  rw [zero_smul,add_zero] at hc
  rw [(CapProject.lift_d (he z hz) v).unique hc]
  have hl' : ‖fderiv ℝ (d.W h) (1,y,s,z)‖ ≤ L := by
    simpa only [zero_mul,exp_zero,one_mul,norm_iteratedFDeriv_one,pow_zero,mul_one] using ht _ (hm _ hz)
  exact ((fderiv ℝ (d.W h) (1,y,s,z)).le_of_opNorm_le hl' _).trans_eq (by
    simp [PhaseWindow.axis,Prod.norm_def])

end Tangential.CapTrack
