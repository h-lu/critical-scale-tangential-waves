module
public import Proofs.PhaseStep.Initial

/-! At zero deformation the two leading fields are independent of the slow coordinate. -/
@[expose] public noncomputable section
namespace Tangential.PhaseStep
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Galerkin PhaseOrbit PhasePath PhaseScale PhaseScalar PhaseLaw PhasePoly
open PhaseDecay hiding wave
open scoped RealInnerProductSpace

variable {g : Geometry} {c : Cells} {F : ℝ → Field} {P : Line} {p : Point}
  {A D W V R E : ℝ → Data} {K J : ℝ → Point → ℝ} {n : ℕ}
  {a B u v w z e r : Data} {k l m j : Point → ℝ} {t s : ℝ}

variable (b : Frame c c.LStar) (h : ActionData c F P) (hg : g.Admissible)

def origin (p : Point) : Point := (0,0,p.2.2)

lemma origin_mem (hp : p ∈ band g c) (hz : p.1 = 0) : origin p ∈ band g c := by
  simpa only [band,origin,mem_ofPred_eq,hz,Geometry.slopePath,zero_mul,add_zero] using hp

lemma profile_constant (g : Geometry) (hz : p.1 = 0) :
    initial b g p = initial b g (origin p) := by
  rcases p with ⟨ρ,y,Z⟩
  change ρ = 0 at hz
  subst ρ
  exact (start_constant b g Z y).1

include b in
lemma speed_constant (g : Geometry) (hz : p.1 = 0) :
    PhaseScale.rate g c p = PhaseScale.rate g c (origin p) := by
  rcases p with ⟨ρ,y,Z⟩
  change ρ = 0 at hz
  subst ρ
  exact (start_constant b g Z y).2

include h hg

lemma first_constant (hp : p ∈ band g c) (hz : p.1 = 0) :
    first b g p = first b g (origin p) := by
  have ht := stable g c
  have hu := (initial_regular b h hg).family
  funext s
  have hd := circle ht hu hp s 0
  have hv := circle ht hu (origin_mem hp hz) s 0
  rw [sweep_zero] at hd hv
  have he : (fun t => initial b g (sweep p t) s) =
      (fun t => initial b g (sweep (origin p) t) s) :=
    funext fun t => congrFun (profile_constant b g (p:=sweep p t) hz) _
  rw [he] at hd
  simp only [first,Pi.mul_apply,scalar,speed_constant b g hz,hd.unique hv]

variable (ht : Trial g c A D K W V) (hs : Start b g A D K W V)
  (hc : Constant g c A D K W V)
include ht hs hc

omit h hg in
lemma slow_profile (t : ℝ) : Same g c (slowD (W t)) 0 := by
  apply slow_zero_slice (ht.profile.value t)
  intro p hp hz
  change W t p = W t (origin p)
  rw [hc.profile t p hp hz,hc.profile t (origin p) (origin_mem hp hz) rfl,hs.profile,
    profile_constant b g hz]

lemma slow_momentum (t : ℝ) : Same g c (slowD (V t)) 0 := by
  apply slow_zero_slice (ht.momentum.value t)
  intro p hp hz
  change V t p = V t (origin p)
  rw [hc.momentum t p hp hz,hc.momentum t (origin p) (origin_mem hp hz) rfl,hs.momentum,
    first_constant b h hg hp hz]

omit h hg hs ht in
lemma drift_same {W : ℝ → Data} (hw : Profiles g c W) (t : ℝ)
    (he : Same g c (W t) (W 0)) (hd : Same g c (slowD (W t)) 0) :
    Same g c (PhaseLaw.drift t (K t) (W t)) (PhaseLaw.drift 0 (K 0) (W 0)) := by
  intro p hp hz
  funext s
  simp only [PhaseLaw.drift,Pi.add_apply,Pi.smul_apply,Pi.mul_apply,hd _ hp hz,
    theta_slice (hw.value t) (hw.value 0) he _ hp hz,scalar,hc.speed t p hp hz,
    Pi.zero_apply,smul_zero,zero_smul]

end Tangential.PhaseStep
