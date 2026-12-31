module
public import Proofs.MomentData.Affine

/-! The fixed-profile estimates extend to both terms of the moving spectral source. -/
@[expose] public noncomputable section
namespace Tangential.MomentData
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open MomentSize MomentFlux TubeMeasure Reflection TubeWeak TubeSource Deformation
open scoped RealInnerProductSpace

variable {g : Geometry} {h a η y : ℝ} {R r f u v : Field} {b : Setup g h R}
  {A θ Y : ℕ → ℝ} {F : ℕ → Field} {w : Double} {W : ℕ → Double}
  {P : ℝ → Field}


lemma Affine.project (k : Affine g h P) (b : Setup g h R) (hf : Regular g f) (a : ℝ) :
    g.projected h (P a) f =
      (1-a) • g.projected h (P 0) f + a • g.projected h (P 1) f := by
  have h0 := (MomentSize.scalar b (k.profile 0) hf).smul (1-a)
  have h1 := (MomentSize.scalar b (k.profile 1) hf).smul a
  apply ((MomentSize.scalar b (k.profile a) hf).smooth.continuous.ae_eq_iff_eq volume
    (h0.add h1).smooth.continuous).mp
  exact (TubeMoment.all_fibers b hf.mem).mono fun _ hy => k.pair b hy a

lemma Affine.converges (k : Affine g h P) (b : Setup g h R)
    (hs : Strong g F f) (ha : Tendsto A atTop (𝓝 a)) :
    Converges g.ell (fun i => g.projected h (P (A i)) (F i)) (g.projected h (P a) f) := by
  have he : (fun i => g.projected h (P (A i)) (F i)) = fun i =>
      (1-A i) • g.projected h (P 0) (F i) + A i • g.projected h (P 1) (F i) :=
    funext fun i => k.project b (hs.terms i) _
  rw [he,k.project b hs.limit]
  exact ((hs.project b (k.profile 0)).smul (ha.const_sub 1)).add
    ((hs.project b (k.profile 1)).smul ha)

def speed (g : Geometry) (h : ℝ) (R r f : Field) (η : ℝ) :=
  mix η (g.projected h (TubeLap.B g h r) f)
    (backward g h R f (TubeLap.B g h (mirror g h R r)))

def load (g : Geometry) (h : ℝ) (R r u f : Field) (η a : ℝ) :=
  mix η (g.projected h (action g h u r a) f)
    (backward g h R f (action g h u (mirror g h R r) a))

lemma velocity_size (b : Setup g h R) (hr : TubeLap.Profile g h r)
    (hs : Strong g F f) (ht : Tendsto θ atTop (𝓝 η)) :
    Converges g.ell (fun i => speed g h R r (F i) (θ i)) (speed g h R r f η) :=
  (hs.project b (hr.velocity b)).mix (hs.project b (moving b ((moving b hr).velocity b))) ht

lemma load_size (b : Setup g h R) (hu : g.Solution h u) (hr : TubeLap.Profile g h r)
    (hs : Strong g F f) (ht : Tendsto θ atTop (𝓝 η)) (ha : Tendsto A atTop (𝓝 a)) :
    Converges g.ell (fun i => load g h R r u (F i) (θ i) (A i)) (load g h R r u f η a) :=
  ((action_affine b hu hr).converges b hs ha).mix
    (((action_affine b hu (moving b hr)).reflect b).converges b hs ha) ht

end Tangential.MomentData
