module
public import Proofs.CapSample.Trace

/-! Data for a normalized comparison on a finite time window, written in normal-time order. -/
@[expose] public noncomputable section
namespace Tangential.CapSample
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild PhasePath PhaseOrbit PhaseDisk CapOrbit CapDrift CapField CapTrack

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {p q : PhasePath.Point} {α β K D B C e R L ε I₁ : ℝ} {u v f F G : Field}
    {X Y z : Pt} {i j k m : ℕ} {z₀ : ℝ → Pt} {T J η θ : ℝ}

def coeff (d : Built g c A I₀) (h t I δ η : ℝ) (v : Field) : Field :=
  fun x => CylPath.pot d h 1 I δ (x.1,x.2+t) - η*v x

structure View (d : Built g c A I₀) (a D : ℝ) where
  h : ℝ
  t : ℝ
  I : ℝ
  δ : ℝ
  s : ℝ
  η : ℝ
  size : ℝ
  tol : ℝ
  v : Field
  path : CylPath.Path d h 1 I
  arc_mem : h*t ∈ Icc 0 g.ell
  arg_mem : CylPath.phase d h 1 I δ t ∈ Icc (-π) π
  pos : 0 < η
  small : η ≤ tol
  width : 1 ≤ size
  unit : tol ≤ 1
  reg : ContDiff ℝ ∞ v
  sup : ∀ x : Pt, |x.2| ≤ size → |v x| ≤ 2
  peak : 1/2 ≤ |v (s,0)|
  growth : ∀ x, a*|x.1|-D ≤ coeff d h t I δ η v x ∧ |coeff d h t I δ η v x| ≤ D*(1+|x.1|)
  approx : ∀ x : Pt, |x.2| ≤ size → |lap v x - coeff d h t I δ η v x*v x| ≤ tol
  zero : ∀ q ∈ CapProject.axes, omega (column d h (base h t (zed d h I δ t)) q) (trace d h t v) = 0

lemma coeff_eq (d : Built g c A I₀) (h t I δ : ℝ) (hη : 0 < η) (f : Field) (x : Pt) :
    coeff d h t I δ η (lens t η (CapInterp.diff d h f I δ)) x =
      CapInterp.potential d h f I δ (shiftPt t x) := by
  rw [coeff,lens_eq,mul_inv_cancel_left₀ hη.ne',CylPath.pot_eq,CapInterp.diff,Pi.sub_apply]
  change 2*(state d h (shiftPt t x) - free d h I δ (shiftPt t x)) -
    (CapField.value d h f (shiftPt t x) - free d h I δ (shiftPt t x)) = _
  rw [CapInterp.potential]
  ring

lemma normal_scale (hη : 0 < η) (he : |a| ≤ b*η) : |η⁻¹*a| ≤ b := by
  rw [abs_mul,abs_of_pos (inv_pos.mpr hη),inv_mul_le_iff₀ hη,mul_comm]
  exact he

lemma make (w : Sample d B h f z₀) (hp : 0 < amplitude d h f z₀)
    (he : amplitude d h f z₀ ≤ e) (he' : e ≤ 1) (hr : 1 ≤ R)
    (ht : h*t ∈ Icc 0 g.ell) (hs : amplitude d h f z₀/2 ≤ |(gap d h f t (z₀ t)).1 s|)
    (I δ : ℝ) (hi : CylPath.Path d h 1 I)
    (ha : CylPath.phase d h 1 I δ t ∈ Icc (-π) π) (hz : zed d h I δ t = z₀ t)
    (hb : ∀ x : Pt, |x.1-t| ≤ R+1 →
      |CapInterp.diff d h f I δ x| ≤ 2*amplitude d h f z₀)
    (hg : ∀ x : Pt, a*|x.2|-D ≤ CapInterp.potential d h f I δ x ∧
      |CapInterp.potential d h f I δ x| ≤ D*(1+|x.2|))
    (hc : ∀ x : Pt, |x.1-t| ≤ R →
      |lap (CapInterp.diff d h f I δ) x - CapInterp.potential d h f I δ x*
        CapInterp.diff d h f I δ x| ≤ e*amplitude d h f z₀) :
    ∃ m : View d a D, m.h = h ∧ m.size = R ∧ m.tol = e := by
  let η := amplitude d h f z₀
  let u := CapInterp.diff d h f I δ
  have hu := CapInterp.diff_reg hi w.reg δ
  have hp' : 0 < η := hp
  refine ⟨⟨h,t,I,δ,s,η,R,e,lens t η u,hi,ht,ha,hp,he,hr,he',lens_smooth hu t η,?_,?_,?_,?_,
    fun _ hq => w.normalized hi hz η hq⟩,rfl,rfl,rfl⟩
  · intro x hx
    exact normal_scale hp' (hb (shiftPt t x) (by
      simpa only [shiftPt,add_sub_cancel_right] using hx.trans (le_add_of_nonneg_right zero_le_one)))
  · change 1/2 ≤ |lens t η (CapInterp.diff d h f I δ) (s,0)|
    rw [lens_eq,shiftPt,zero_add,abs_mul,abs_of_pos (inv_pos.mpr hp'),le_inv_mul_iff₀ hp',
      CapInterp.diff,Pi.sub_apply,free_eq]
    simp only [hz,mul_one_div]
    exact hs
  · intro x
    rw [coeff_eq d _ _ _ _ hp']
    exact hg (shiftPt t x)
  intro x hx
  rw [coeff_eq d _ _ _ _ hp',lens_lap hu,lens_eq,mul_left_comm _ (η⁻¹),← mul_sub]
  exact normal_scale hp' (hc (shiftPt t x) (by simpa [shiftPt] using hx))

end Tangential.CapSample
