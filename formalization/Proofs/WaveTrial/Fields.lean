module
public import Proofs.WaveTube.Lift

/-! A single approximate family, its normalized phase derivative and the associated physical potential. -/
@[expose] public noncomputable section
namespace Tangential.WaveTrial
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild CylPath CylStrip TubeMeasure WaveTube CylColumns CylSize

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {M V f u v w F G : Field} {C B D T L R e ε l μ γ : ℝ} {p : Pt} {i j : ℕ}

variable {b : CircleFamily}


def mask (d : Built g c A I₀) (h : ℝ) : Field := fun x => d.χ (√h*x.1)
def long (d : Built g c A I₀) (h I δ : ℝ) := mask d h * wave d h 1 I δ
def column (d : Built g c A I₀) (h I δ : ℝ) := mask d h * E d h 1 I δ et
def trial (d : Built g c A I₀) (h I δ : ℝ) := WaveTube.lift g h (long d h I δ)
def psi (d : Built g c A I₀) (h I δ : ℝ) := WaveTube.lift g h (column d h I δ)
def state (d : Built g c A I₀) (h I δ : ℝ) := Geometry.recover A h (trial d h I δ)
def potential (d : Built g c A I₀) (h I δ : ℝ) := g.potential h (state d h I δ)
def family (d : Built g c A I₀) (b : CircleFamily) : Waves :=
  ⟨d.approx,fun h _ I δ => trial d h I δ,b⟩

lemma circuit (hv : d.Valid h) (hz : (family d b).Root g I₀ P h n I) :
    Circuit d h 1 I n := of_along (P:=P) hv ⟨zero_le_one,le_rfl⟩ hz

lemma trial_eq (d : Built g c A I₀) (b : CircleFamily) (h : ℝ) (n : ℕ) (I : ℝ) :
    (family d b).trial h n I = trial d h I := rfl

lemma physical_eq (d : Built g c A I₀) (hh : 0 < h) (I δ : ℝ) (x : Pt) :
    potential d h I δ x = 2*(g.Bh A h x - trial d h I δ x) := by
  simp only [potential,Geometry.potential,state,Geometry.recover,Pi.sub_apply,Pi.smul_apply,
    smul_eq_mul,Geometry.Bh]
  field_simp
  ring

lemma mask_smooth (d : Built g c A I₀) (h : ℝ) :
    Smooth (g.ell/h) (mask d h) :=
  ⟨d.inner.1.comp (f:=fun x : Pt => √h*x.1) (by fun_prop),rfl⟩

lemma masked (d : Built g c A I₀) (hf : Smooth (g.ell/h) f) : Compact g h (mask d h*f) :=
  ⟨(mask_smooth d h).mul hf,fun x hx => by
    rw [Pi.mul_apply,mask,PhaseSeries.vanishes d.inner ((by norm_num : (1:ℝ)/2 ≤ 1).trans hx),
      zero_mul]⟩

variable (z : Circuit d h 1 I n)
include z

lemma compact (δ : ℝ) : Compact g h (long d h I δ) :=
  masked d ⟨z.wave_smooth.comp (f:=fun x => (δ,x)) (by fun_prop),z.wave_period δ⟩

lemma phase_compact (δ : ℝ) : Compact g h (column d h I δ) :=
  masked d (E_period z δ et)

lemma test (δ : ℝ) : testOn g.Ω (trial d h I δ) :=
  (compact z δ).test ⟨d.geo,z.pos⟩ z.valid.2.2.1

lemma phase_test (δ : ℝ) : testOn g.Ω (psi d h I δ) :=
  (phase_compact z δ).test ⟨d.geo,z.pos⟩ z.valid.2.2.1

lemma smooth : ContDiff ℝ ∞ (Function.uncurry (trial d h I)) :=
  WaveTube.joint ⟨d.geo,z.pos⟩ z.valid.2.2.1 (compact z)
    (((mask_smooth d h).reg.comp contDiff_snd).mul z.wave_smooth)

lemma phase_smooth : ContDiff ℝ ∞ (Function.uncurry (psi d h I)) :=
  WaveTube.joint ⟨d.geo,z.pos⟩ z.valid.2.2.1 (phase_compact z)
    (((mask_smooth d h).reg.comp contDiff_snd).mul (E_smooth z.toPath et))

lemma value (δ : ℝ) (hx : x ∈ WaveTube.strip g h) : trial d h I δ (place g h x) = long d h I δ x :=
  (compact z δ).value ⟨d.geo,z.pos⟩ hx

lemma phase_value (δ : ℝ) (hx : x ∈ WaveTube.strip g h) : psi d h I δ (place g h x) = column d h I δ x :=
  (phase_compact z δ).value ⟨d.geo,z.pos⟩ hx

end Tangential.WaveTrial
