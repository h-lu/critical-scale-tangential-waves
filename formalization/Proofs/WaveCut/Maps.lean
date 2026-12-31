module
public import Proofs.WaveCut.Cost

/-! Linear test maps in both directions and control on all parts of the tube. -/
@[expose] public noncomputable section
namespace Tangential.WaveCut
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild CylPath CylStrip TubeMeasure WaveTube WaveTrial

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {M V f u v w F G : Field} {C B D T L R e ε l μ γ : ℝ} {p : Pt} {i j : ℕ}

variable {k : ℕ} {m θ : ℝ}


def down (g : Geometry) (k : ℕ) (h : ℝ) : Field →ₗ[ℝ] Field where
  toFun f := WaveTube.lift g h (window k h*f)
  map_add' f u := by rw [mul_add,map_add]
  map_smul' a f := by rw [mul_smul_comm,map_smul]; rfl

def up (g : Geometry) (k : ℕ) (h : ℝ) : Field →ₗ[ℝ] Field where
  toFun f := window k h * read g h f
  map_add' f u := by funext x; exact mul_add _ _ _
  map_smul' a f := by funext x; exact mul_left_comm _ _ _

lemma w_smooth (k : ℕ) (h T : ℝ) : Smooth T (window k h) :=
  ⟨((angle_smooth k h).comp contDiff_fst).cos,rfl⟩

lemma w_zero (k : ℕ) (hx : 1/4 ≤ |√h*x.1|) : window k h x = 0 := by
  rw [window,angle_out k hx,cos_pi_div_two]

lemma near_zero (k : ℕ) (hx : 1/3 ≤ |√h*x.1|) (u : Field) :
    window k h * u =ᶠ[𝓝 x] fun _ => 0 := by
  have ht : Continuous (fun x : Pt => |√h*x.1|) := by fun_prop
  have hl : 1/4 < |√h*x.1| := by linarith
  filter_upwards [ht.continuousAt.eventually (lt_mem_nhds hl)] with p hp
  exact (congrArg (· * u p) (w_zero k (le_of_lt hp))).trans (zero_mul _)

lemma support (k : ℕ) (hf : Smooth (g.ell/h) f) : Compact g h (window k h*f) :=
  ⟨(w_smooth k h _).mul hf,fun x hx =>
    (near_zero k (show 1/3 ≤ |√h*x.1| by linarith) f).eq_of_nhds⟩

variable (z : Circuit d h 1 I n)
include z

lemma down_test (k : ℕ) (hf : Smooth (g.ell/h) f) : testOn g.Ω (down g k h f) :=
  (support k hf).test ⟨d.geo,z.pos⟩ z.valid.2.2.1

lemma up_zero (k : ℕ) (hx : x ∉ WaveTube.strip g h) (f : Field) :
    up g k h f =ᶠ[𝓝 x] fun _ => 0 := by
  have hc := lt_of_not_ge (mt (near (x:=x) z.valid) hx)
  exact near_zero k (show 1/3 ≤ |√h*x.1| by linarith) _

lemma up_strip (k : ℕ) (hf : ContDiffOn ℝ ∞ f g.Ω) :
    Strip (g.ell/h) (1/√h) (up g k h f) := by
  refine ⟨⟨contDiff_iff_contDiffAt.mpr (fun x => ?_),?_⟩,z.length,fun p hp => ?_⟩
  · by_cases hx : x ∈ WaveTube.strip g h
    · exact (w_smooth k h (g.ell/h)).reg.contDiffAt.mul (read_reg d.geo hx hf)
    exact (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq (up_zero z k hx f)
  · funext p
    change window k h p*f (place g h (p.1,p.2+g.ell/h)) = window k h p*f (place g h p)
    rw [place_period d.geo z.pos]
  have hl := (div_lt_iff₀' (sqrt_pos.mpr z.pos)).mp hp
  have hu : 1/4 ≤ |√h*p.1| := by
    rw [abs_mul,abs_of_nonneg (sqrt_nonneg _)]
    linarith
  change window k h p * _ = _
  rw [w_zero k hu,zero_mul]

lemma outer_zone (hx : x ∉ zone g) : √h/8 ≤ g.distCurve x := by
  have he : g.r₀ ≤ g.distCurve x := not_lt.mp hx
  linarith only [sqrt_nonneg h,z.valid.2.2.1,he]

omit z in
lemma outer_strip (hg : g.Admissible) (hh : 0 < h) (hx : x ∈ WaveTube.strip g h)
    (hv : 1/8 ≤ |√h*x.1|) : √h/8 ≤ g.distCurve (place g h x) := by
  rw [distance_eq hg hx,scaled_abs hh]
  linarith only [mul_le_mul_of_nonneg_left hv (sqrt_nonneg h)]

end Tangential.WaveCut
