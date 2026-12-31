module
public import Proofs.SelectStress.Moving

/-! Local smooth convergence controls both coordinate derivatives at arbitrary moving points. -/
@[expose] public noncomputable section
namespace Tangential.SelectCell
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild Tangential.Geometry CapField SelectStress SectionSample

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {u v f W : Field} {i j : ℕ} {C B β R : ℝ}
    {L Y Z₁ : Steps} {U D : Solutions} {φ : ℕ → ℕ} {H S : Line} {X : ℕ → Pt}

open Wall.Blowup

lemma first_order (hw : LocalSmooth D W) (hx : Tendsto X atTop (𝓝 x)) :
    (∀ᶠ n in atTop, DifferentiableAt ℝ (D n) (X n)) ∧
    Tendsto (fun n => fderiv ℝ (D n) (X n)) atTop (𝓝 (fderiv ℝ W x)) := by
  have hi (ε : ℝ) (he : 0 < ε) :
      ∀ᶠ n in atTop, DifferentiableAt ℝ (D n) (X n) ∧
        ‖fderiv ℝ (D n) (X n) - fderiv ℝ W (X n)‖ < ε := by
    filter_upwards [hx.norm.eventually (ge_mem_nhds (lt_add_one _)),
      hw.2 1 (2*(‖x‖+1)) ε (by positivity) he] with n hn ht
    have ha := ht (X n) ((mag_le_norm _).trans (by linarith only [hn]))
    have hd := ha.1.differentiableAt (by norm_num)
    exact ⟨hd,by simpa only [norm_iteratedFDeriv_one,fderiv_sub hd (hw.1.differentiable (by simp) _)] using ha.2⟩
  have he : Tendsto (fun n => fderiv ℝ (D n) (X n) - fderiv ℝ W (X n)) atTop (𝓝 0) :=
    Metric.tendsto_nhds.mpr fun ε hε => (hi ε hε).mono fun n hn => by
      rw [dist_zero_right]
      exact hn.2
  refine ⟨(hi 1 one_pos).mono fun _ h => h.1,?_⟩
  have hs := hw.1.continuous_fderiv (by simp)
  simpa only [Function.comp_def,sub_add_cancel,zero_add] using he.add ((hs.tendsto x).comp hx)

lemma first_both (hw : LocalSmooth D W) (hx : Tendsto X atTop (𝓝 x)) :
    Tendsto (fun n => dx (D n) (X n)) atTop (𝓝 (dx W x)) ∧
    Tendsto (fun n => dy (D n) (X n)) atTop (𝓝 (dy W x)) := by
  obtain ⟨hd,he⟩ := first_order hw hx
  rw [dx_eq (hw.1.differentiable (by simp) x),dy_eq (hw.1.differentiable (by simp) x)]
  have hv (p : Pt) := ((show Continuous (fun m : Pt →L[ℝ] ℝ => m p) from
    continuous_id.clm_apply continuous_const).tendsto _).comp he
  exact ⟨(hv (1,0)).congr' (hd.mono fun n hn => (dx_eq hn).symm),
    (hv (0,1)).congr' (hd.mono fun n hn => (dy_eq hn).symm)⟩

def spot (h y t s : ℝ) : Pt := (y/h+t,s)
def cellPoint (g : Geometry) (y t s : ℝ) : Pt := (scale g y*s,scale g y*t)

lemma spot_eq (hg : g.Admissible) (hh : 0 < h) (A : ℝ → Field) (u : Field) (y t s : ℝ) :
    raw g h (deficit A h u) (spot h y t s) =
      scale g y ^ 2 * g.Scaled A h u y (cellPoint g y t s) := by
  have hρ := scale_pos hg y
  have he : h*(y/h+t) = y + h/scale g y*(scale g y*t) := by field_simp
  have hh' : h*s = h/scale g y*(scale g y*s) := by field_simp
  simp only [Scaled,raw,Function.comp_apply,WaveSpatial.position,spot,cellPoint,
    ← third_sq (hg.pos y)]
  rw [he,hh',show third (g.κ y) = scale g y from rfl,mul_div_cancel₀ _ (pow_ne_zero 2 hρ.ne')]

lemma spot_d (hg : g.Admissible) (hh : 0 < h) (A : ℝ → Field) (u : Field) (y t s : ℝ) :
    dx (raw g h (deficit A h u)) (spot h y t s) =
      scale g y ^ 3 * dy (g.Scaled A h u y) (cellPoint g y t s) ∧
    dy (raw g h (deficit A h u)) (spot h y t s) =
      scale g y ^ 3 * dx (g.Scaled A h u y) (cellPoint g y t s) := by
  let F := raw g h (deficit A h u)
  let G := g.Scaled A h u y
  have he := spot_eq hg hh A u y
  have hx : (fun z => F (y/h+z,s)) =
      fun z => scale g y ^ 2 * G (scale g y*s,scale g y*z) := funext fun z => he z s
  have hy : (fun z => F (y/h+t,z)) =
      fun z => scale g y ^ 2 * G (scale g y*z,scale g y*t) := funext fun z => he t z
  constructor
  · have h₀ := congrArg (fun f : Line => deriv f t) hx
    rw [deriv_comp_const_add (f:=fun z => F (z,s)),deriv_const_mul_field,
      deriv_comp_mul_left _ (fun z => G (scale g y*s,z)),smul_eq_mul,← mul_assoc,← pow_succ] at h₀
    exact h₀
  have h₀ := congrArg (fun f : Line => deriv f s) hy
  rw [deriv_const_mul_field,deriv_comp_mul_left _ (fun z => G (z,scale g y*t)),
    smul_eq_mul,← mul_assoc,← pow_succ] at h₀
  exact h₀

end Tangential.SelectCell
