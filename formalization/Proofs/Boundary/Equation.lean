module
public import Proofs.Boundary.Identity

@[expose] public noncomputable section
namespace Tangential.Wall
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {S : Set Pt} {u r s t : Field} {h a : ℝ} {g : Geometry}

lemma Domain.smooth_of_poly (d : Domain S) (hu : Classical S u) (hn : Neumann S u)
    (hr : ContDiffOn ℝ ∞ r (closure S)) (hs : ContDiffOn ℝ ∞ s (closure S))
    (ht : ContDiffOn ℝ ∞ t (closure S)) (he : ∀ z ∈ S, -lap u z = poly r s t u z) :
    ContDiffOn ℝ ∞ u (closure S) := by
  have hc := hu.1.continuousOn
  have hp := poly_cont hr.continuousOn hs.continuousOn ht.continuousOn hc
  obtain ⟨hb,hw⟩ := d.classical_weak hu hn hp he
  exact (d.smooth_neumann hb (d.mass hp) hw
    (show Polynomial S (jet u) (poly r s t u) r s t from ⟨hr,hs,ht,EventuallyEq.rfl⟩)
    hc EventuallyEq.rfl).1

def source₀ (g : Geometry) (h : ℝ) : Field := fun x => (g.q x ^ 2 - g.p x ^ 2) / h ^ 3
def source₁ (g : Geometry) (h : ℝ) : Field := fun x => 2 * g.p x / h ^ 3
def source₂ (h : ℝ) : Field := fun _ => -1 / h ^ 3

lemma smooth₀ (hg : g.Admissible) : ContDiffOn ℝ ∞ (source₀ g h) g.closed :=
  ((hg.smooth_q.pow 2).sub (hg.smooth_p.pow 2)).div_const _

lemma smooth₁ (hg : g.Admissible) : ContDiffOn ℝ ∞ (source₁ g h) g.closed :=
  (contDiffOn_const.mul hg.smooth_p).div_const _

lemma source_iff (hh : 0 < h) (x : Pt) :
    -lap u x = poly (source₀ g h) (source₁ g h) (source₂ h) u x ↔
    -(h^3)*lap u x + (u x-g.p x)^2 - g.q x ^ 2 = 0 := by
  simp only [poly,source₀,source₁,source₂,Pi.add_apply,Pi.mul_apply]
  field_simp
  constructor <;> intro he <;> linarith only [he]

lemma _root_.Tangential.Geometry.Solution.smooth (hu : g.Solution h u) (hg : g.Admissible) :
    ContDiffOn ℝ ∞ u g.closed :=
  (domain hg).smooth_of_poly hu.2.1 hu.2.2.1 (smooth₀ hg) (smooth₁ hg)
    (t:=source₂ h) contDiffOn_const (fun x hx => (source_iff hu.1 x).mpr (hu.2.2.2 x hx))

lemma _root_.Tangential.Geometry.Solution.potential_smooth
    (hu : g.Solution h u) (hg : g.Admissible) :
    ContDiffOn ℝ ∞ (g.potential h u) g.closed :=
  (contDiffOn_const.mul ((hu.smooth hg).sub hg.smooth_p)).div_const _

end Tangential.Wall
