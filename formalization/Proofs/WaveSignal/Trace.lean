module
public import Proofs.WaveSignal.Principal

/-! Reading the two frozen traces and their derivatives from stretched tube coordinates. -/
@[expose] public noncomputable section
namespace Tangential.WaveSignal
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild WaveShape WaveSheet WaveSpatial WaveTrial WaveParam CylPath PhaseBound PhaseWindow

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {α β μ ε C B L K e : ℝ} {φ : Profile} {F G : ℝ → Profile}
  {f : Line} {u v : Field} {i j : ℕ}

open WaveTubeJets

def select {E : Type*} [Sub E] (b : Bool) (u v : E) := if b then u-v else u

def weight (b : Bool) (I : ℝ) := if b then √(2*I) else 1

def observed (d : Built g c A I₀) (b : Bool) (h I δ : ℝ) : Line :=
  g.trace (select b (corrected d h I δ) (d.approx.ref h))

def scan (f : Line) (h : ℝ) := fun t => f (h*t)

def principal (d : Built g c A I₀) (h I δ : ℝ) (b : Bool) :=
  select b (base d h I δ) (base d h 0 0)

lemma base_smooth (z : Path d h 1 I) (δ : ℝ) :
    ContDiff ℝ ∞ (base d h I δ) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  have hf : ContDiffAt ℝ ∞ (PhaseReference.cut d h) (point d h I δ x) :=
    (d.inner.1.contDiffAt.comp _ (by fun_prop :
      ContDiffAt ℝ ∞ (fun p : WPoint => √h*p.2.2.1) _)).mul
        (d.profile.smooth 0 z.pos (point_mem z δ x))
  exact hf.comp x (point_reg z δ).contDiffAt

lemma principal_smooth (z : Path d h 1 I) (δ : ℝ) (b : Bool) :
    ContDiff ℝ ∞ (principal d h I δ b) := by
  cases b
  · exact base_smooth z δ
  exact (base_smooth z δ).sub (base_smooth (path_zero z) 0)

lemma observation (z : Circuit d h 1 I n) (δ : ℝ) (b : Bool) (t : ℝ) :
    scan (observed d b h I δ) h t = principal d h I δ b (t,0) + WaveSpatial.residual d h I δ (t,0) := by
  have hx : |h*(0:ℝ)| < g.r₀ := by simpa using d.geo.tubular.1
  have h₁ := base_eq z δ (x:=(t,0)) hx
  have h₂ := reference_eq (d:=d) z.valid (x:=(t,0)) hx
  cases b <;> simp only [scan,observed,select,Bool.false_eq_true,ite_false,ite_true,Geometry.trace,
    Pi.sub_apply,corrected,Pi.add_apply,principal,h₁,h₂,WaveSpatial.residual,Function.comp_apply,
    position,mul_zero,Arc.tube_zero]
  ring

lemma extension (z : Ready d P C h I δ n) (b : Bool) (J : Wall.Layer.Patch g) (hC : 0 < C) :
    scan (observed d b h I δ) h =
      fun t => (principal d h I δ b + z.extension J hC) (t,0) := by
  funext t
  have hx : |h*(0:ℝ)| < g.r₀ := by simpa using d.geo.tubular.1
  rw [observation z.path,Pi.add_apply,z.agree J hC (x:=(t,0)) hx]
  rfl

lemma observed_smooth (z : Ready d P C h I δ n) (b : Bool) (hC : 0 < C) :
    ContDiff ℝ ∞ (observed d b h I δ) := by
  obtain ⟨J⟩ := Wall.Layer.patch_exists d.geo
  have hf : ContDiff ℝ ∞ (scan (observed d b h I δ) h) := by
    rw [extension z b J hC]
    exact ((principal_smooth z.path.toPath δ b).add (z.smooth J hC)).comp
      (f:=fun t => (t,0)) (by fun_prop)
  have he : observed d b h I δ = fun y => scan (observed d b h I δ) h (y/h) := by
    funext y; rw [scan,mul_div_cancel₀ _ z.path.pos.ne']
  rw [he]
  exact hf.comp (f:=fun y => y/h) (by fun_prop)

lemma observed_per (d : Built g c A I₀) (b : Bool) (h I δ : ℝ) :
    Function.Periodic (observed d b h I δ) g.ell :=
  d.geo.periodic.comp _

lemma jets (z : Ready d P C h I δ n) (b : Bool) (hC : 0 < C) (i : ℕ) (t : ℝ) :
    iteratedDeriv i (scan (observed d b h I δ) h) t =
      select b (mixed (base d h I δ) i 0 (t,0)) (mixed (base d h 0 0) i 0 (t,0)) +
        mixed (WaveSpatial.residual d h I δ) i 0 (t,0) := by
  obtain ⟨J⟩ := Wall.Layer.patch_exists d.geo
  have hx : |h*(0:ℝ)| < g.r₀ := by simpa using d.geo.tubular.1
  rw [extension z b J hC]
  have he (u : Field) : iteratedDeriv i (fun r => u (r,0)) t = mixed u i 0 (t,0) := by
    simp only [mixed,iteratedDeriv_zero]
  rw [he,mixed_add (principal_smooth z.path.toPath δ b) (z.smooth J hC),Pi.add_apply,
    (mixed_near (near z J hC (x:=(t,0)) hx) i 0).eq_of_nhds]
  cases b
  · rfl
  simp only [principal,select,ite_true,mixed_sub (base_smooth z.path.toPath δ)
    (base_smooth (path_zero z.path.toPath) 0),Pi.sub_apply]

end Tangential.WaveSignal
