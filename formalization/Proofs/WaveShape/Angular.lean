module
public import Proofs.WaveTurns.Pair

/-! Continuous normalization of the first two angular derivatives, also at the collapsed orbit. -/
@[expose] public noncomputable section
namespace Tangential.WaveShape
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild PhasePath CylColumns

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {α β μ ε C B K L : ℝ} {φ ψ : Profile} {p : WPoint}
  {q : ℝ × ℝ × ℝ} {f : Line} {u : Field}

def face (y I α : ℝ) : WPoint := (1,y,0,polar I α)
def first (φ : Profile) (y I α : ℝ) := fderiv ℝ φ (face y I α) (dir et α)

def front (d : Built g c A I₀) : Profile := d.coeff.W 0

def slope (d : Built g c A I₀) := first (front d)
def bend (d : Built g c A I₀) := first (angular (front d))

lemma inside (hi : I ∈ Icc 0 I₀) (y α : ℝ) : face y I α ∈ wRange I₀ :=
  ⟨⟨zero_le_one,le_rfl⟩,(PhaseDisk.act_eq hi.1 α).trans_le hi.2⟩

lemma regular (d : Built g c A I₀) (hp : p ∈ wRange I₀) : ContDiffAt ℝ ∞ (front d) p :=
  d.profile.reg 0 p hp

lemma angle_smooth (hf : ContDiffAt ℝ ∞ φ p) :
    ContDiffAt ℝ ∞ (angular φ) p :=
  (hf.fderiv_right (m:=∞) (by simp)).clm_apply
    (show ContDiffAt ℝ ∞ (fun q : WPoint => ((0,0,0,rot q.2.2.2) : WPoint)) p from
      by unfold rot; fun_prop)

lemma continuous_first (hf : ContDiffAt ℝ ∞ φ (face q.1 q.2.1 q.2.2)) :
    ContinuousAt (fun z : ℝ × ℝ × ℝ => first φ z.1 z.2.1 z.2.2) q := by
  have hv : Continuous (fun α => dir et α) := by
    simp only [dir,arm_t,PhaseSection.insert]
    fun_prop
  have hp : Continuous (fun z : ℝ × ℝ × ℝ => face z.1 z.2.1 z.2.2) := by
    unfold face polar
    fun_prop
  exact ((hf.fderiv_right (m:=∞) (by simp)).continuousAt.comp (f:=fun z : ℝ × ℝ × ℝ =>
    face z.1 z.2.1 z.2.2) hp.continuousAt).clm_apply
      (hv.comp (continuous_snd.comp continuous_snd)).continuousAt

lemma angular_eq (φ : Profile) (y I α : ℝ) :
    angular φ (face y I α) = √(2*I)*first φ y I α := by
  unfold angular first face
  rw [dir_t,map_smul,smul_eq_mul]

lemma first_deriv (hf : DifferentiableAt ℝ φ (face y I α)) :
    HasDerivAt (fun t => φ (face y I t)) (√(2*I)*first φ y I α) α := by
  rw [← angular_eq]
  have hp : HasDerivAt (face y I) (0,0,0,rot (polar I α)) α :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk
      ((hasDerivAt_const _ _).prodMk (polar_deriv I α)))
  exact hf.hasFDerivAt.comp_hasDerivAt α hp

lemma slope_deriv (d : Built g c A I₀) (hi : I ∈ Icc 0 I₀) (y α : ℝ) :
    HasDerivAt (fun t => front d (face y I t)) (√(2*I)*slope d y I α) α :=
  first_deriv ((regular d (inside hi y α)).differentiableAt (by simp))

lemma bend_deriv (d : Built g c A I₀) (hi : I ∈ Icc 0 I₀) (y α : ℝ) :
    HasDerivAt (fun t => √(2*I)*slope d y I t) (√(2*I)*bend d y I α) α := by
  have he := first_deriv ((angle_smooth (regular d (inside hi y α))).differentiableAt (by simp))
  simp only [angular_eq] at he
  exact he

lemma front_per (d : Built g c A I₀) : Function.Periodic (front d) (yShift g) :=
  (d.coeff.regular d.act d.geo 0).period

lemma angle_per (hf : Function.Periodic φ (yShift g)) :
    Function.Periodic (angular φ) (yShift g) := by
  rintro ⟨ρ,y,s,Z⟩
  simp only [yShift,Prod.mk_add_mk,add_zero,angular,yper hf]

lemma first_per (hf : Function.Periodic φ (yShift g)) (y I α : ℝ) :
    first φ (y+g.ell) I α = first φ y I α := by
  rw [first,first,face,face,yper hf]

lemma cycle (φ : Profile) (y I α : ℝ) : first φ y I (α+tau) = first φ y I α := by
  simp only [first,dir,arm_t,face,polar,tau,sin_add_two_pi,cos_add_two_pi]

end Tangential.WaveShape
