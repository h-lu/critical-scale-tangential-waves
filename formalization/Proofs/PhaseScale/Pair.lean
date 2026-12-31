module
public import Proofs.PhaseScale.Normal

/-! Action scaling of the averaged angular product and the phase solvability condition. -/
@[expose] public noncomputable section
namespace Tangential.PhaseScale
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Galerkin PhaseGraph PhaseDisk PhasePath PhaseOrbit PhaseScalar PhaseSolve PhaseModel
open PhaseDecay hiding wave
open scoped RealInnerProductSpace

variable {g : Geometry} {c : Cells} {F : ℝ → Field} {P : Line} {Z : Pt} {j α s r : ℝ}
  {p q : Point} {m n : Point → ℝ} {u v w : Data} {x : Pt}
variable (b : Frame c c.LStar) (h : ActionData c F P) (hg : g.Admissible)

lemma undo (g : Geometry) (v : Data) (hp : 0 < slope g (base p)) (s : ℝ) :
    length g p ^ 4 * normalize g v (down g p) (length g p*s) = v p s := by
  have ht := length_pos hp
  rw [normalize,up_down hp,show length g (down g p) = length g p from rfl,
    inv_mul_cancel_left₀ ht.ne',mul_inv_cancel_left₀ (pow_ne_zero _ ht.ne')]

lemma undo_wave (g : Geometry) (v : Data) (hp : 0 < slope g (base p)) :
    length g p ^ 2 • wave (restore g (normalize g v)) p = wave v p := by
  funext z
  change length g (sweep p z.2)^2 * (length g (sweep p z.2)^2 *
    normalize g v (down g (sweep p z.2)) (length g (sweep p z.2)*z.1)) = _
  rw [← mul_assoc,← pow_add,show 2+2 = 4 from rfl,undo g v (p:=sweep p z.2) hp]
  rfl

include hg

lemma mean_scale {v' u' : Data} (hu : Family (unitBand g c) u) (hv : Family (unitBand g c) v)
    (hp : p ∈ band g c)
    (he : wave u' p = length g p ^ 2 • stretchS (length g p) (wave u (down g p)))
    (he' : wave v' p = length g p ^ 2 • stretchS (length g p) (wave v (down g p))) :
    mean u' v' p = length g p ^ 3 * mean u v (down g p) := by
  have hs := (unit_domain hg c).stable
  have ht := length_pos (p:=p) (g:=g) hp.1
  rw [mean,he,he',pair_smul,pair_smul_right,
    pair_scale (wave_core hs hu (down_mem hp)).smooth.continuous
      (wave_core hs hv (down_mem hp)).smooth.continuous ht,mean]
  field_simp

lemma mean_angular (hu : Family (unitBand g c) u) (hv : Family (unitBand g c) v)
    (hp : p ∈ band g c) :
    mean (theta (restore g u)) (theta (restore g v)) p =
      length g p ^ 3 * mean (theta u) (theta v) (down g p) :=
  mean_scale hg (angular_family hu) (angular_family hv) hp (angular_wave hg hu hp)
    (angular_wave hg hv hp)

lemma compatibility (hu : Family (unitBand g c) u) (hv : Family (band g c) v)
    (hp : p ∈ unitBand g c) (he : mean v (theta (restore g u)) (up g p) = 0) :
    mean (normalize g v) (theta u) p = 0 := by
  have ht := length_pos (p:=up g p) (g:=g) hp.1
  have hh := mean_scale hg (normalize_family hg hv) (angular_family hu) (up_mem hp)
    (wave_restore g (normalize g v) _) (angular_wave hg hu (up_mem hp))
  rw [down_up hp.1] at hh
  rw [mean,← undo_wave g v (p:=up g p) hp.1,pair_smul,mul_div_assoc,← mean,hh] at he
  exact (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (pow_ne_zero _ ht.ne'))).resolve_left
    (pow_ne_zero _ ht.ne')

end Tangential.PhaseScale
