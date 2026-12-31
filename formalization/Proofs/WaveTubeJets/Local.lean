module
public import Proofs.WaveTubeJets.Model

/-! Locality, additivity and rescaling of the frozen mixed derivative convention. -/
@[expose] public noncomputable section
namespace Tangential.WaveTubeJets
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild Wall Wall.Layer Rates

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {ι : Type*} {m : Model ι} {F G : ι → Field} {i j k : ℕ} {C B R e : ℝ}
  {u v f : Field}

lemma mixed_zero (u : Field) : mixed u 0 0 = u := by rw [mixed_eq]; rfl

lemma next_x (f : Field) (i j : ℕ) : mixed f (i+1) j = dx (mixed f i j) := by
  rw [mixed_eq,mixed_eq,Function.iterate_succ_apply']

lemma next_y (f : Field) (j : ℕ) : mixed f 0 (j+1) = dy (mixed f 0 j) := by
  rw [mixed_eq,mixed_eq,Function.iterate_succ_apply']; rfl

lemma mixed_smooth (hf : ContDiff ℝ ∞ f) (i j : ℕ) :
    ContDiff ℝ ∞ (mixed f i j) := by
  induction i with
  | zero =>
    induction j with
    | zero => rw [mixed_zero]; exact hf
    | succ j hj => rw [next_y]; exact dy_smooth hj
  | succ i hi => rw [next_x]; exact dx_smooth hi

lemma mixed_sub (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (i j : ℕ) :
    mixed (u-v) i j = mixed u i j - mixed v i j := by
  induction i with
  | zero =>
    induction j with
    | zero => simp only [mixed_zero]
    | succ j hj =>
      rw [next_y,next_y,next_y,hj]
      exact dy_sub ((mixed_smooth hu _ _).differentiable (by simp))
        ((mixed_smooth hv _ _).differentiable (by simp))
  | succ i hi =>
    rw [next_x,next_x,next_x,hi]
    exact dx_sub ((mixed_smooth hu _ _).differentiable (by simp))
      ((mixed_smooth hv _ _).differentiable (by simp))

lemma mixed_add (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (i j : ℕ) :
    mixed (u+v) i j = mixed u i j + mixed v i j := by
  have he := mixed_sub (u:=u+v) (hu.add hv) hv i j
  rw [add_sub_cancel_right] at he
  exact (eq_sub_iff_add_eq.mp he).symm

lemma mixed_near (he : u =ᶠ[𝓝 x] v) (i j : ℕ) :
    mixed u i j =ᶠ[𝓝 x] mixed v i j := by
  induction i with
  | zero =>
    induction j with
    | zero => rw [mixed_zero,mixed_zero]; exact he
    | succ j hj => rw [next_y,next_y]; exact TubeLap.dy_congr hj
  | succ i hi => rw [next_x,next_x]; exact TubeLap.dx_congr hi

lemma rescale (hh : 0 < h) (hv : ContDiff ℝ ∞ v) (he : dilate u h =ᶠ[𝓝 x] v)
    (i j : ℕ) :
    h^(i+j) * |mixed u i j (h*x.1,h*x.2)| = |mixed v i j x| := by
  have hn : u =ᶠ[𝓝 (h*x.1,h*x.2)] dilate v h⁻¹ := by
    have ht : Tendsto (fun z : Pt => (h⁻¹*z.1,h⁻¹*z.2)) (𝓝 (h*x.1,h*x.2)) (𝓝 x) := by
      convert (show Continuous (fun z : Pt => (h⁻¹*z.1,h⁻¹*z.2)) from by fun_prop).tendsto
        (h*x.1,h*x.2) using 2
      simp [hh.ne']
    filter_upwards [ht.eventually he] with p hp
    simpa only [dilate,mul_inv_cancel_left₀ hh.ne',Prod.mk.eta] using hp
  rw [(mixed_near hn i j).eq_of_nhds,Deformation.mixed_dilate hv,Pi.smul_apply,smul_eq_mul,
    dilate,inv_mul_cancel_left₀ hh.ne',inv_mul_cancel_left₀ hh.ne',Prod.mk.eta,abs_mul,
    abs_of_pos (by positivity : 0 < (h⁻¹)^(i+j)),inv_pow,mul_inv_cancel_left₀
      (pow_pos hh _).ne']

end Tangential.WaveTubeJets
