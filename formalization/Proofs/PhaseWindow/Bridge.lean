module
public import Proofs.PhaseWindow.Polynomial

/-! Coordinate identities connecting formal transport to the exact Fréchet drift in the statement. -/
@[expose] public noncomputable section
namespace Tangential.PhaseWindow
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PhasePath PhaseUpper PhaseBuild PhaseBound

variable {g : Geometry} {c : Cells} {A : ℝ → Field}
  {I ρ y s t a : ℝ} {q : KPoint} {x : WPoint} {Z : Pt} {n m : ℕ}
  {F G J : ℝ → Profile} {K L : ℝ → Speed} {p : Point} {k : Point → ℝ}

open PhaseDecay PhaseOrbit
variable {u v : Data}

lemma write_diff (hu : Regular g c u) (hx : param x ∈ band g c) (v : Point) :
    fderiv ℝ (write u) x (v.1,v.2.1,0,v.2.2) = step v u (param x) x.2.2.1 := by
  have hd := (PhaseJoint.smoothAt hu.family hx x.2.2.1).differentiableAt (by simp)
  rw [write,fderiv_comp x hd (split.differentiable _),split.fderiv,
    ContinuousLinearMap.comp_apply]
  change fderiv ℝ (Function.uncurry u) (split x) (v,0) = _
  rw [PhaseJoint.direction hu.family (z:=split x) hx]
  simp only [PhaseJoint.dir,zero_smul,add_zero]
  rfl

lemma write_ds (u : Data) : sDer (write u) = write (dn u) := rfl

lemma write_angular (hu : Regular g c u) (hx : param x ∈ band g c) :
    angular (write u) x = write (theta u) x :=
  write_diff hu hx (vector (param x))

lemma write_move {K : Speed} (hu : Regular g c u) (hx : param x ∈ band g c)
    (hk : K (toSpeed (param x)) = k (param x)) (t : ℝ) :
    drift t K (write u) x = write (PhaseLaw.drift t k u) x := by
  have hh := congrFun (congrFun (move_eq (fun _ => K) (fun _ => write u)) t) x
  change drift t K (write u) x = t * (fderiv ℝ (write u) x along) +
    K (toSpeed (param x)) * angular (write u) x at hh
  have hs : fderiv ℝ (write u) x along = step slow u (param x) x.2.2.1 :=
    write_diff hu hx slow
  rw [hh,hk,hs,write_angular hu hx]
  rfl

variable (d : Built g c A I)

def formalA (g : Geometry) := fields (PhaseUpper.metric g)
def formalB (n : ℕ) := fields (PhaseStep.trunc (state g c (Wall.Expansion.term d.coeff.T)) (n+1))

lemma small_gap (n : ℕ) :
    Rapid (window I) (n+1) (formalA g * approxV d n - move (approxK d n) (approxW d n)) := by
  have h := d.coeff.expansion.good n
  obtain ⟨E,R,J,he⟩ := h.order
  refine (remainder d he.gap).congr (from_band d (fun t x hx => ?_))
  have hu := h.trial.profile.value t
  have hh := write_move hu hx (label_K d n t hx) t
  change _ = formalA g t x * approxV d n t x - drift t (approxK d n t) (approxW d n t) x
  rw [approxW,hh]
  rfl

def reaction (B F : ℝ → Profile) := (fun t => (2:ℝ) • (B*F) t) - F*F

def equation (M B : ℝ → Profile) (K : ℝ → Speed) (F G : ℝ → Profile) :=
  M * reaction B F - ds (M * ds F) - move K G

lemma small_force (n : ℕ) :
    Rapid (window I) (n+1)
      (equation (formalA g) (formalB d n) (approxK d n) (approxW d n) (approxV d n)) := by
  have h := d.coeff.expansion.good n
  obtain ⟨E,R,J,he⟩ := h.order
  refine (remainder d he.force).congr (from_band d (fun t x hx => ?_))
  have hh := write_move (h.trial.momentum.value t) hx (label_K d n t hx) t
  unfold equation move approxV
  simp only [Pi.sub_apply,hh]
  rfl

lemma small_flux (n : ℕ) :
    Bounded (disk I) (n+1) (fun t =>
      PhaseLaw.flux (PhaseStep.trunc d.coeff.u n t) (PhaseStep.trunc d.coeff.v n t) -
        PhaseScalar.level) := by
  obtain ⟨E,R,J,he⟩ := (d.coeff.expansion.good n).order
  exact speed_remainder d he.flux

end Tangential.PhaseWindow
