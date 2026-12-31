module
public import Proofs.CylNear.Angle

/-! Convergence at moving points of the realized profile and its first Cartesian derivative. -/
@[expose] public noncomputable section
namespace Tangential.CylNear
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild CylForm CylStrip CylPath CylColumns CylSize CylReturn CylLow CylFlat

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {M V f u : Field} {B C D T L R l e ε : ℝ} {S : System c T M V} {v : Pt}

open Wall.Blowup
variable {q : ℕ → Section d B R} {α : ℝ} {z : ℕ → ℝ} {p : ℕ → Pt}


def site (g : Geometry) (c : Cells) (ρ y I α : ℝ) (x : Pt) : WPoint :=
  (ρ,y,x.1,polar I (g.Kpath c (ρ,y,I)*x.2+α))

def leadE (d : Built g c A I₀) (ρ y I α : ℝ) (v : Pt) : Field := fun x =>
  fderiv ℝ (d.coeff.W 0) (site g c ρ y I α x) (dir v (g.Kpath c (ρ,y,I)*x.2+α))

lemma profile_close (d : Built g c A I₀) (m : ℕ) :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ z ∈ wRange I₀,
      ‖iteratedFDeriv ℝ m (fun p => d.W h p - d.coeff.W 0 p) z‖ ≤ C*h := by
  obtain ⟨C,hC,hb⟩ := d.profile_error 0 m one_pos
  refine ⟨C,hC,?_⟩
  filter_upwards [Wall.small_iff.mp hb] with h he z hz
  have hu : 1 ≤ exp (1*|z.2.2.1|) := Real.one_le_exp_iff.mpr (by positivity)
  simpa only [Nat.zero_add,Finset.range_one,Finset.sum_singleton,pow_zero,one_mul,pow_one] using
    (le_mul_of_one_le_left (norm_nonneg _) hu).trans (he z hz)

namespace Section
variable (w : Section d B R)

def point (x : Pt) := d.approx.longPoint w.h w.ρ w.I w.δ (w.offset x)

lemma in_range (x : Pt) : w.point x ∈ wRange I₀ := w.z.point w.δ _

lemma point_eq (x : Pt) : w.point x =
    (w.ρ,w.h*(x.2+w.t),x.1,polar w.I (w.arg x.2)) := by
  rw [arg,Function.Periodic.sub_zsmul_eq (CylPath.circle w.I)]
  rfl

lemma eval (x v : Pt) :
    w.localize (E d w.h w.ρ w.I w.δ v) x =
      fderiv ℝ (d.W w.h) (w.point x) (dir v (w.arg x.2)) := by
  have h : Function.Periodic (dir v) tau := fun y =>
    congrArg PhaseSection.insert (arm_per v y)
  rw [arg,Function.Periodic.sub_zsmul_eq h,col_E w.z.toPath]
  rfl

end Section

namespace Limit
variable (H : Limit q s ρ y I α)
include H

lemma site_mem (x : Pt) : site g c ρ y I α x ∈ wRange I₀ :=
  ⟨H.slope,(PhaseDisk.act_eq H.act.1 _).trans_le H.act.2⟩

lemma points (hp : Tendsto p atTop (𝓝 x)) :
    Tendsto (fun j => (q j).point (p j)) atTop (𝓝 (site g c ρ y I α x)) := by
  simp_rw [Section.point_eq]
  have hpol : Continuous (fun v : Pt => polar v.1 v.2) := by unfold polar; fun_prop
  exact H.rho.prodMk_nhds ((H.slow hp.snd_nhds).prodMk_nhds (hp.fst_nhds.prodMk_nhds
    ((hpol.tendsto _).comp (H.action.prodMk_nhds (H.phase hp.snd_nhds)))))

lemma value (hp : Tendsto p atTop (𝓝 x)) :
    Tendsto (fun j => d.W (q j).h ((q j).point (p j))) atTop
      (𝓝 (g.Wpath c ρ y x.1 (g.Kpath c (ρ,y,I)*x.2+α) I)) := by
  obtain ⟨C,_,hc⟩ := profile_close d 0
  have he : Tendsto (fun j => d.W (q j).h ((q j).point (p j)) - d.coeff.W 0 ((q j).point (p j)))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a:=fun j => C*(q j).h) ?_ (by simpa using H.small_h.const_mul C)
    filter_upwards [H.small.eventually hc] with j hj
    simpa only [norm_iteratedFDeriv_zero] using hj _ ((q j).in_range (p j))
  have hv := (d.profile.reg 0 _ (H.site_mem x)).continuousAt.tendsto.comp (H.points hp)
  rw [← d.coeff.leading d.act d.geo d.range.2 H.slope _ _ _ H.act]
  simpa only [Function.comp_def,sub_add_cancel,zero_add,site] using he.add hv

lemma differential (hp : Tendsto p atTop (𝓝 x)) :
    Tendsto (fun j => fderiv ℝ (d.W (q j).h) ((q j).point (p j))) atTop
      (𝓝 (fderiv ℝ (d.coeff.W 0) (site g c ρ y I α x))) := by
  obtain ⟨C,_,hc⟩ := profile_close d 1
  have he : Tendsto (fun j => fderiv ℝ (d.W (q j).h) ((q j).point (p j)) -
      fderiv ℝ (d.coeff.W 0) ((q j).point (p j))) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a:=fun j => C*(q j).h) ?_ (by simpa using H.small_h.const_mul C)
    filter_upwards [H.small.eventually hc] with j hj
    have hl := (q j).in_range (p j)
    have h1 : DifferentiableAt ℝ (d.W (q j).h) ((q j).point (p j)) :=
      (d.profile.smooth 0 (q j).z.pos hl).differentiableAt (by simp)
    simpa only [norm_iteratedFDeriv_one,fderiv_fun_sub h1
      ((d.profile.reg 0 _ hl).differentiableAt (by simp))] using hj _ hl
  have hv := ((d.profile.reg 0 _ (H.site_mem x)).fderiv_right (m:=0)
    (by simp)).continuousAt.tendsto.comp (H.points hp)
  simpa only [Function.comp_def,sub_add_cancel,zero_add] using he.add hv

lemma columns (v : Pt) : Follows
    (fun j => (q j).localize (E d (q j).h (q j).ρ (q j).I (q j).δ v))
    (leadE d ρ y I α v) := by
  intro x p hp
  simp_rw [Section.eval]
  have hu := ((dir_smooth v).continuous.tendsto _).comp (H.phase hp.snd_nhds)
  have he : Continuous (fun w : (WPoint →L[ℝ] ℝ) × WPoint => w.1 w.2) :=
    continuous_fst.clm_apply continuous_snd
  exact (he.tendsto _).comp ((H.differential hp).prodMk_nhds hu)

end Limit

end Tangential.CylNear
