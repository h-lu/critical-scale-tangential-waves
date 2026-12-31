module
public import Proofs.WaveShape.Margin

/-! Leading phase contributions to the first two derivatives in stretched arclength. -/
@[expose] public noncomputable section
namespace Tangential.WaveSignal
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild WaveShape WaveSheet WaveSpatial WaveTrial WaveParam CylPath PhaseBound PhaseWindow

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {α β μ ε C B L K e : ℝ} {φ : Profile} {F G : ℝ → Profile}
  {f : Line} {u v : Field} {i j : ℕ}

def spin (d : Built g c A I₀) (G : ℝ → Profile) := pull d.K * angleD G
def signal (d : Built g c A I₀) (i : ℕ) := (spin d)^[i] (fun _ => front d)
def err (d : Built g c A I₀) (i : ℕ) := jets d (PhaseReference.cut d) i 0 - signal d i

lemma next (d : Built g c A I₀) (he : Close I₀ 1 F G) :
    Close I₀ 1 (PhaseWindow.move d.K F) (spin d G) := by
  have ha := (he.angle d.geo).factor (pull_bounded d.geo (actualK d)).moderate
    (V:=pull d.K) (PhaseReference.same I₀ 1 _)
  apply Close.of_left (move_rapid d.geo he.left (actualK d))
  rw [move_eq,add_sub_assoc]
  have hl := (powers (PhaseWindow.window I₀) 1).moderate.times (he.left.next PhaseWindow.along)
  rw [Nat.add_zero] at hl
  simp only [pow_one] at hl
  exact hl.add ha.error

lemma approx (d : Built g c A I₀) (i : ℕ) :
    Close I₀ 1 (jets d (PhaseReference.cut d) i 0) (signal d i) := by
  induction i with
  | zero =>
    exact Close.of_left (PhaseReference.truncate d 0).left (PhaseReference.difference d)
  | succ i ih =>
    rw [jets,signal,Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact next d ih

lemma uniform (d : Built g c A I₀) (i : ℕ) :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ y I α, I ∈ Icc 0 I₀ →
      |err d i h (face y I α)| ≤ C*h ∧
      |err d i h (face y I α) - err d i h (face y 0 0)| ≤ C*h*√(2*I) := by
  have he : Rapid (PhaseWindow.window I₀) 1 (err d i) := (approx d i).error
  obtain ⟨C,hC,hu⟩ := he.base 0
  obtain ⟨B,hB,hb⟩ := he.estimate 1 0
  refine ⟨C+B,by positivity,?_⟩
  filter_upwards [hu,hb,he.reg,Wall.Jet.small_one] with h ht hd hr hh y I α hi
  have hp := hh.1
  constructor
  · apply le_trans _ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB.le) hp.le)
    simpa only [weight,zero_mul,exp_zero,one_mul,pow_one] using ht _ (inside hi y α)
  have he := WaveSheet.radial hi (φ:=err d i h) hr (B:=B*h)
    (fun w hw => by simpa only [zero_mul,exp_zero,one_mul,norm_iteratedFDeriv_one,pow_one] using hd w hw)
    (by positivity) y 0 α
  have hz : face y 0 0 = (1,y,0,0) := by simp [face,polar]
  rw [hz]
  exact he.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left hC.le) hp.le) (sqrt_nonneg _))

lemma spin_value (d : Built g c A I₀) (F : ℝ → Profile) (hi : 0 ≤ I) (y α h : ℝ) :
    spin d F h (face y I α) = CylPath.rate d h 1 I y * angular (F h) (face y I α) := by
  change d.K h (1,y,action (polar I α)) * _ = _
  rw [PhaseDisk.act_eq hi]
  rfl

lemma first (d : Built g c A I₀) (hi : 0 ≤ I) (y α h : ℝ) :
    signal d 1 h (face y I α) = CylPath.rate d h 1 I y * (√(2*I) * slope d y I α) := by
  rw [signal,Function.iterate_one,spin_value d _ hi,angular_eq]
  rfl

lemma second (d : Built g c A I₀) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ y I α, I ∈ Icc 0 I₀ →
      signal d 2 h (face y I α) = CylPath.rate d h 1 I y ^ 2 * (√(2*I)*bend d y I α) := by
  filter_upwards [(approx d 1).right.reg] with h hr y I α hi
  have hv := (bend_deriv d hi y α).const_mul (CylPath.rate d h 1 I y)
  have hu := first_deriv ((hr _ (inside hi y α)).differentiableAt (by simp))
  rw [← angular_eq,show (fun t => signal d 1 h (face y I t)) = _ from
    funext (fun t => first d hi.1 y t h)] at hu
  rw [signal,show 2 = 1+1 from rfl,Function.iterate_succ_apply',spin_value d _ hi.1]
  change _ * angular (signal d 1 h) _ = _
  rw [hu.unique hv,sq,mul_assoc]

end Tangential.WaveSignal
