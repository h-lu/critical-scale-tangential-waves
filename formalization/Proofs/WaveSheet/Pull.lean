module
public import Proofs.WaveLevel.Finish

/-! Profile calculus in the variables t = y/h and s = r/h. -/
@[expose] public noncomputable section
namespace Tangential.WaveSheet
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild CylPath WaveTrial WaveParam PhaseBound PhaseWindow

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {u v f : Field} {F G : ℝ → Profile} {φ : Profile} {i j k : ℕ}
  {C B K e R : ℝ}

def point (d : Built g c A I₀) (h I δ : ℝ) (x : Pt) : WPoint :=
  d.approx.longPoint h 1 I δ x.swap

def read (d : Built g c A I₀) (h I δ : ℝ) (φ : Profile) : Field :=
  φ ∘ point d h I δ

def jets (d : Built g c A I₀) (F : ℝ → Profile) (i j : ℕ) : ℝ → Profile :=
  (PhaseWindow.move d.K)^[i] (ds^[j] F)

lemma point_mem (z : Path d h 1 I) (δ : ℝ) (x : Pt) :
    point d h I δ x ∈ wRange I₀ := z.point δ x.swap

lemma point_reg (z : Path d h 1 I) (δ : ℝ) :
    ContDiff ℝ ∞ (point d h I δ) :=
  z.long_smooth.comp (f:=fun x : Pt => (δ,x.2,x.1)) (by fun_prop)

lemma x_deriv (z : Path d h 1 I) (δ : ℝ)
    (hf : DifferentiableAt ℝ φ (point d h I δ x)) :
    dx (read d h I δ φ) x = drift h (d.K h) φ (point d h I δ x) := by
  have hp := (CylColumns.polar_deriv I _).scomp x.1 (z.derivative δ x.1)
  have hu : HasDerivAt (fun t => point d h I δ (t,x.2))
      (0,h,0,CylPath.rate d h 1 I (h*x.1) • rot (polar I (phase d h 1 I δ x.1))) x.1 :=
    (hasDerivAt_const _ _).prodMk ((show HasDerivAt (fun t => h*t) h x.1 by
      simpa using (hasDerivAt_id' x.1).const_mul h).prodMk
        ((hasDerivAt_const _ _).prodMk hp))
  refine (hf.hasFDerivAt.comp_hasDerivAt x.1 hu).deriv.trans ?_
  simp only [drift,point,Approximation.longPoint,PhaseDisk.act_eq z.act.1]
  rfl

lemma y_deriv (d : Built g c A I₀) (h I δ : ℝ) (φ : Profile) :
    dy (read d h I δ φ) = read d h I δ (sDer φ) := rfl

lemma rapid (d : Built g c A I₀) (hf : Rapid (PhaseWindow.window I₀) k F) (i j : ℕ) :
    Rapid (PhaseWindow.window I₀) k (jets d F i j) := by
  unfold jets
  induction i with
  | zero =>
    rw [Function.iterate_zero_apply]
    induction j with
    | zero => exact hf
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact ds_rapid ih
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact move_rapid d.geo ih (actualK d)

lemma evaluate (d : Built g c A I₀) (hf : Rapid (PhaseWindow.window I₀) k F) (i j : ℕ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ I, Path d h 1 I → ∀ δ,
      mixed (read d h I δ (F h)) i j = read d h I δ (jets d F i j h) := by
  simp only [mixed_eq]
  induction i with
  | zero =>
    exact Eventually.of_forall fun h I _ δ => by
      simp only [jets,Function.iterate_zero_apply]
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [Function.iterate_succ_apply',ih,y_deriv,Function.iterate_succ_apply' ds]
        rfl
  | succ i ih =>
    filter_upwards [ih,(rapid d hf i j).reg] with h he hr I z δ
    rw [Function.iterate_succ_apply' dx,he I z δ]
    funext x
    rw [x_deriv z δ ((hr _ (point_mem z δ x)).differentiableAt (by simp))]
    unfold jets
    rw [Function.iterate_succ_apply']
    rfl

lemma read_bound (d : Built g c A I₀) (hf : Rapid (PhaseWindow.window I₀) k F) (i j : ℕ) :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ I, Path d h 1 I → ∀ δ x,
      |mixed (read d h I δ (F h)) i j x| ≤ C*h^k := by
  obtain ⟨C,hC,hb⟩ := (rapid d hf i j).base 0
  refine ⟨C,hC,?_⟩
  filter_upwards [evaluate d hf i j,hb] with h he hv I z δ x
  rw [he I z δ]
  simpa only [read,Function.comp_apply,weight,zero_mul,exp_zero,one_mul] using hv _ (point_mem z δ x)

end Tangential.WaveSheet
