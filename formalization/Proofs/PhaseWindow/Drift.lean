module
public import Proofs.PhaseWindow.Pull

/-! Normal and angular derivatives and the exact drift on families of profiles. -/
@[expose] public noncomputable section
namespace Tangential.PhaseWindow
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PhasePath PhaseUpper PhaseBuild PhaseBound

variable {g : Geometry} {c : Cells} {A : ℝ → Field}
  {I ρ y s t a : ℝ} {q : KPoint} {x : WPoint} {Z : Pt} {n m : ℕ}
  {F G J : ℝ → Profile} {K L : ℝ → Speed} {p : Point} {k : Point → ℝ}

def vertical : WPoint := (0,0,1,0)
def along : WPoint := (0,1,0,0)
def axis (v : Pt) : WPoint := (0,0,0,v)
def ds (F : ℝ → Profile) := fun t => sDer (F t)
def angleD (F : ℝ → Profile) := fun t => angular (F t)
def move (K : ℝ → Speed) (F : ℝ → Profile) := fun t => drift t (K t) (F t)

lemma vertical_eq {f : Profile} (hf : DifferentiableAt ℝ f x) :
    sDer f x = fderiv ℝ f x vertical := by
  have hv : HasDerivAt (fun s => (x.1,x.2.1,s,x.2.2.2)) vertical x.2.2.1 :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk
      ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)))
  exact (hf.hasFDerivAt.comp_hasDerivAt _ hv).deriv

lemma ds_eq (h : smooth (window I) F) :
    Near (window I) (PhaseBound.diff vertical F) (ds F) := by
  filter_upwards [h.differentiable] with t ht x hx
  exact (ht x hx).mono fun _ hh => (vertical_eq hh).symm

lemma ds_rapid (h : Rapid (window I) n F) : Rapid (window I) n (ds F) :=
  (h.next vertical).congr (ds_eq h.reg)

lemma angle_eq (F : ℝ → Profile) : angleD F =
    (fun _ (x : WPoint) => -x.2.2.2.2) * PhaseBound.diff (axis (1,0)) F +
    (fun _ (x : WPoint) => x.2.2.2.1) * PhaseBound.diff (axis (0,1)) F := by
  funext t x
  have he : (0,0,0,rot x.2.2.2) =
      -x.2.2.2.2 • axis (1,0) + x.2.2.2.1 • axis (0,1) := by
    ext <;> simp [axis,rot]
  simp only [angleD,angular,he,map_add,map_smul,smul_eq_mul,
    PhaseBound.diff,Pi.add_apply,Pi.mul_apply]

lemma angle_rapid (hg : g.Admissible) (h : Rapid (window I) n F) :
    Rapid (window I) n (angleD F) := by
  have hu := periodic hg (I:=I) (k:=fun p => -p.2.2.2) (fun _ _ => by fun_prop) (fun _ => rfl)
  have hv := periodic hg (I:=I) (k:=fun p => p.2.2.1) (fun _ _ => by fun_prop) (fun _ => rfl)
  rw [angle_eq]
  simpa only [zero_add] using! (hu.moderate.times (h.next (axis (1,0)))).add
    (hv.moderate.times (h.next (axis (0,1))))

lemma move_eq (K : ℝ → Speed) (F : ℝ → Profile) : move K F =
    (fun t _ => t) * PhaseBound.diff along F + pull K * angleD F := by
  funext t x
  have he : (0,t,0,K t (label x) • rot x.2.2.2) = t • along +
      K t (label x) • axis (rot x.2.2.2) := by ext <;> simp [along,axis]
  change fderiv ℝ (F t) x (0,t,0,K t (label x) • rot x.2.2.2) = _
  rw [he,map_add,map_smul,map_smul]
  rfl

lemma move_rapid (hg : g.Admissible) (h : Rapid (window I) n F)
    (hk : Bounded (actions I) 0 K) : Rapid (window I) n (move K F) := by
  rw [move_eq]
  simpa only [zero_add] using ((parameter (window I)).moderate.times (h.next along)).add
    ((pull_bounded hg hk).moderate.times (angle_rapid hg h))

end Tangential.PhaseWindow
