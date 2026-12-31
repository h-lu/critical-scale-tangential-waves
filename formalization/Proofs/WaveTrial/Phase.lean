module
public import Proofs.WaveTrial.Fields

/-! The exact cut lift, the angular derivative and matching of the two operator coefficients. -/
@[expose] public noncomputable section
namespace Tangential.WaveTrial
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild CylPath CylStrip TubeMeasure WaveTube CylColumns CylSize

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {M V f u v w F G : Field} {C B D T L R e ε l μ γ : ℝ} {p : Pt} {i j : ℕ}

variable {b : CircleFamily}


lemma periodic (d : Built g c A I₀) (h I : ℝ) : Function.Periodic (trial d h I) tau := by
  intro δ
  have he : wave d h 1 I (δ+tau) = wave d h 1 I δ := by
    funext x
    simp only [wave,Function.comp_apply,Approximation.longPoint,← add_assoc,(circle I) _]
  rw [trial,trial,long,long,he]

lemma exact_metric (d : Built g c A I₀) (hx : |√h*x.1| ≤ 1) :
    met d h 1 x = jac g h x := by
  simp only [met,Approximation.longMetric,Approximation.metric,Built.approx,jac,factor,WaveTube.slow,
    d.outer.2.1 _ hx,one_mul,mul_one]

lemma front_eq (d : Built g c A I₀) (hx : |√h*x.1| ≤ 1) :
    bg d h 1 x = g.Bh A h (place g h x) := by
  simp only [bg,front,Approximation.extendedB,Built.approx,d.geo.path_one,d.outer.2.1 _ hx,
    one_mul,Geometry.B₀,add_sub_cancel,place,chart,WaveTube.slow]
 

variable (z : Circuit d h 1 I n)
include z

lemma cut (b : CircleFamily) (δ : ℝ) :
    g.CutLift (trial d h I δ) ((family d b).trialFormula h I δ) := by
  constructor
  · intro y r hr
    have he := value z δ (x:=(r/h,y/h)) (by
      change |h*(r/h)| < g.r₀
      rwa [mul_div_cancel₀ _ z.pos.ne'])
    simp only [place,chart,WaveTube.slow,mul_div_cancel₀ _ z.pos.ne',long,Pi.mul_apply,mask,
      wave,Function.comp_apply,Approximation.longPoint] at he
    exact he
  intro x _ hx
  exact off ⟨d.geo,z.pos⟩ (show x ∉ zone g from not_lt.mpr hx)

lemma phase_derivative (δ : ℝ) (x : Pt) :
    HasDerivAt (fun t => trial d h I t x) (√(2*I)*psi d h I δ x) δ := by
  by_cases hx : x ∈ zone g
  · obtain ⟨y,hy,rfl⟩ := represent d.geo z.pos hx
    simp_rw [value z _ hy,phase_value z _ hy]
    simp only [long,column,Pi.mul_apply]
    rw [mul_left_comm]
    exact (phase_d z.toPath δ y).const_mul _
  have he (t : ℝ) : trial d h I t x = 0 := off ⟨d.geo,z.pos⟩ hx
  have hf : psi d h I δ x = 0 := off ⟨d.geo,z.pos⟩ hx
  simp_rw [he,hf,mul_zero]
  exact hasDerivAt_const _ _

lemma psi_eq (hi : 0 < I) (b : CircleFamily) (δ : ℝ) :
    (family d b).psi h n I δ = psi d h I δ := by
  ext x
  rw [Waves.psi,trial_eq,Pi.smul_apply,smul_eq_mul,phaseDeriv,(phase_derivative z δ x).deriv,
    inv_mul_cancel_left₀ (Real.sqrt_pos.mpr (mul_pos two_pos hi)).ne']

lemma exact_potential (δ : ℝ) (hx : |√h*x.1| ≤ 1/3) :
    potential d h I δ (place g h x) = pot d h 1 I δ x := by
  rw [physical_eq d z.pos,value z δ (near z.valid (hx.trans (by norm_num))),
    long,Pi.mul_apply,mask,d.inner.2.1 _ hx,one_mul,pot_eq,front_eq d (hx.trans (by norm_num))]

end Tangential.WaveTrial
