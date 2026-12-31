module
public import Proofs.WaveSpatial.Size

/-! Smooth representatives for the local interpolation argument, from a single patch for both solutions. -/
@[expose] public noncomputable section
namespace Tangential.WaveSpatial
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild CylPath WaveTrial WaveParam WaveEquation WaveSheet WaveTubeJets Wall.Layer

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {u v f : Field} {i j k : ℕ} {C B K e R : ℝ}

def base (d : Built g c A I₀) (h I δ : ℝ) := read d h I δ (PhaseReference.cut d h)

def position (g : Geometry) (h : ℝ) (x : Pt) := g.tube (h*x.1) (h*x.2)

lemma base_reg (z : Circuit d h 1 I n) (δ : ℝ) : ContDiff ℝ ∞ (base d h I δ) :=
  (WaveTrial.compact z δ).smooth.reg.comp (f:=fun x : Pt => (x.2,x.1)) (by fun_prop)

lemma base_eq (z : Circuit d h 1 I n) (δ : ℝ) (hx : |h*x.2| < g.r₀) :
    base d h I δ x = trial d h I δ (position g h x) :=
  (WaveTrial.value z δ (x:=x.swap) hx).symm

lemma reference_eq (hv : d.Valid h) (hx : |h*x.2| < g.r₀) :
    base d h 0 0 x = d.approx.ref h (position g h x) := by
  rw [position,PhaseReference.on_tube d hv.1 hx,mul_div_cancel_left₀ _ hv.1.ne']
  simp only [base,WaveSheet.read,Function.comp_apply,WaveSheet.point,Approximation.longPoint,polar,mul_zero,
    sqrt_zero,zero_smul]
  rfl

namespace Ready
variable (z : Ready d P C h I δ n) (b : Patch g) (hC : 0 < C)

def firstSample : Sample g C := ⟨h,A h,z.path.valid.2.1,z.upper,z.first⟩
def secondSample : Sample g C := ⟨h,WaveLevel.actual d h I δ,z.path.valid.2.1,z.sol,z.size⟩

def extension : Field :=
  (zoom b hC z.firstSample - zoom b hC z.secondSample) - base d h I δ

lemma smooth : ContDiff ℝ ∞ (z.extension b hC) :=
  ((zoom_smooth b hC z.firstSample).sub (zoom_smooth b hC z.secondSample)).sub
    (base_reg z.path δ)

lemma agree (hx : |h*x.2| < g.r₀) :
    z.extension b hC x = WaveParam.correction d h I δ (position g h x) := by
  have hh := z.path.pos
  rw [extension,Pi.sub_apply,Pi.sub_apply,zoom_eq b hC z.firstSample hx,
    zoom_eq b hC z.secondSample hx,base_eq z.path δ hx]
  change (A h (position g h x) - g.p (position g h x))/h -
    (Geometry.recover A h (corrected d h I δ) (position g h x) - g.p (position g h x))/h -
      trial d h I δ (position g h x) = _
  rw [Geometry.recover,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,corrected,Pi.add_apply]
  field_simp
  ring

end Ready

def Family (d : Built g c A I₀) (P : ℝ) (b : Patch g) (hC : 0 < C) (h : ℝ) (f : Field) :=
  ∃ I δ n, ∃ z : Ready d P C h I δ n, f = z.extension b hC

lemma smooth {b₀ : Patch g} {hC : 0 < C} (hf : Family d P b₀ hC h f) : ContDiff ℝ ∞ f := by
  obtain ⟨_,_,_,z,rfl⟩ := hf
  exact z.smooth _ _

lemma tiny (d : Built g c A I₀) (hP : 0 < P) (b : Patch g) (hC : 0 < C) :
    Tiny (Family d P b hC) id := by
  intro R hR r hr
  obtain ⟨B,hB,hb⟩ := correction_jets d hP 0 r hr
  refine ⟨B,hB,Wall.small_iff.mpr ?_⟩
  filter_upwards [Wall.small_iff.mp hb,local_tube d.geo hR] with h he ht f hf x hx
  obtain ⟨I,δ,n,z,rfl⟩ := hf
  rw [id,z.agree b hC (ht _ hx)]
  simpa only [WaveResidual.jet_zero] using he I n z.path z.low δ (position g h x)

end Tangential.WaveSpatial
