module
public import Proofs.RecoverOrbit.Quantized

/-! Outer exponential tails and strip representatives for the trial and reference fields. -/
@[expose] public noncomputable section
namespace Tangential.RecoverPhysical
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild Tangential.Geometry PhaseDisk CylPath CapOrbit CapTrack CapDrift CapFinish WaveParam RecoverOrbit CapField WaveTrial TubeMeasure 

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {B C D K L M J e ε η I₁ I₂ α β μ q m : ℝ} {f u v : Field}
  {z : ℝ → Pt} {Y : Coordinates} {X : Pt} {i j : ℕ} {b₀ : Waves}

def Lifted (d : Built g c A I₀) (h : ℝ) (I δ : ℝ) (v : Field) :=
  (∀ x : Pt, |h*x.2| < g.r₀ →
    v (WaveSpatial.position g h x) = cut d h x * free d h I δ x) ∧
  ∀ x ∉ zone g, v x = 0

lemma trial_lift (u : Circuit d h 1 I n) (δ : ℝ) :
    Lifted d h I δ (trial d h I δ) :=
  ⟨fun _ hx => (WaveSpatial.base_eq u δ hx).symm,fun _ hx => WaveTube.off ⟨d.geo,u.pos⟩ hx⟩

lemma ref_lift (hv : d.Valid h) : Lifted d h 0 0 (d.approx.ref h) :=
  ⟨fun _ hx => (WaveSpatial.reference_eq hv hx).symm,
    fun _ hx => image_eq_zero_of_notMem_tsupport (PhaseReference.off_tube d hv hx)⟩

def Tail (g : Geometry) (h e : ℝ) (f : Field) :=
  ∀ x ∈ g.closed, √h/3 ≤ g.distCurve x → |f x| ≤ e

theorem tail (d : Built g c A I₀) (hl : g.Localization c A) (hb : 0 < B) :
    AllOrders fun e h => ∀ f, CapField.Bounded g A B h f → Tail g h e f := by
  obtain ⟨a,C,ha,hC,hb'⟩ := decays d hl hb
  intro m hm
  obtain ⟨n,hn⟩ := exists_nat_gt m
  obtain ⟨K,hK,hk⟩ := exp_away ha (show (0:ℝ) < 1/3 by norm_num) n
  filter_upwards [hb',RecoverOrbit.reduce (C*K) hn,self_mem_nhdsWithin] with h he ht hh f hf x hx hd
  have hp := mem_Ioi.mp hh
  have hd' : 0 ≤ g.distCurve x := le_trans (by positivity) hd
  have hs : 1/3 ≤ |√h * (g.distCurve x/h)| := by
    rw [abs_of_nonneg (by positivity),← mul_div_assoc,le_div_iff₀ hp]
    nlinarith only [Real.sq_sqrt hp.le,mul_le_mul_of_nonneg_left hd (sqrt_nonneg h)]
  have hy := hk h hp _ hs
  rw [abs_of_nonneg (by positivity),← mul_div_assoc] at hy
  rw [Real.rpow_natCast,mul_assoc] at ht
  exact (he _ hf x hx).trans ((mul_le_mul_of_nonneg_left hy hC.le).trans ht)

lemma coordinates (d : Built g c A I₀) (hh : 0 < h) (hx : x ∈ zone g) :
    ∃ p : Pt, |p.1| ≤ g.ell/h ∧ |h*p.2| < g.r₀ ∧ WaveSpatial.position g h p = x := by
  rw [← Tube.image ⟨d.geo,hh⟩] at hx
  obtain ⟨p,hp,rfl⟩ := hx
  refine ⟨(p.1/h,p.2),?_,hp.2,?_⟩
  · rw [abs_of_nonneg (div_nonneg hp.1.1 hh.le)]
    exact div_le_div_of_nonneg_right hp.1.2.le hh.le
  simp only [WaveSpatial.position,TubeMeasure.chart,mul_div_cancel₀ _ hh.ne']

end Tangential.RecoverPhysical
