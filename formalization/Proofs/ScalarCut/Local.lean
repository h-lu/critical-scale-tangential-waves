module
public import Proofs.ScalarCut.Trial

/-! Locality of the graph bilinear form on truncated weak jets. -/
@[expose] public noncomputable section
namespace Tangential.ScalarCut
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open ScalarRow ModeTurns PairSpace PairMode TubeMeasure Reflection ReflectLevel Wall Deformation LevelSplit TubeMoment ReflectLift
open scoped RealInnerProductSpace

variable {g : Geometry} {c : Cells} {h a η t : ℝ} {R u f : Field} {ξ : Line}
  {S : Wall.System g h u} {d : Family g h u R} {b : Setup g h R}
  {w : Double} {v : Jet} {x y : space b} {n : ℕ} {p q : Line}

variable {l r T : ℝ} {z : Pt} {D : Set Pt}


def cross (g : Geometry) (h : ℝ) (u : Field) (a : ℝ) (v w : Jet) :=
  h^2 * ((∫ z in g.Ω, v.2.1 z * w.2.1 z) + ∫ z in g.Ω, v.2.2 z * w.2.2 z) +
    (∫ z in g.Ω, (g.potential h u * v.1) z * w.1 z) -
    a * ∫ z in g.Ω, v.1 z * w.1 z

lemma read_gap (S : Wall.System g h u) (a : ℝ) (hx : ScalarRow.Symmetric x)
    (hy : ScalarRow.Symmetric y) {w : Jet} (hv : Rep (front b x) v) (hw : Rep (front b y) w) :
    gap b S a x y = cross g h u a v w := by
  apply (gap_eq S a hx hy).trans
  change S.B _ _ - _*⟪J g.Ω (front b x),J g.Ω (front b y)⟫ = _
  simp only [S.components,inner_eq hv.x hw.x,inner_eq hv.y hw.y,inner_eq (S.coeff hv.val) hw.val,
    inner_eq hv.val hw.val,cross]
  ring

lemma cross_eq (g : Geometry) (h : ℝ) (u : Field) (a : ℝ) {w : Jet}
    (hv : ∀ z ∉ D, v.1 z = 0 ∧ v.2.1 z = 0 ∧ v.2.2 z = 0)
    (hw : ∀ z ∈ D, w.1 z = f z ∧ w.2.1 z = dx f z ∧ w.2.2 z = dy f z) :
    cross g h u a v w = cross g h u a v (jet f) := by
  unfold cross
  have he (p q r : Field) (hp : ∀ z ∉ D, p z = 0) (hq : EqOn q r D) :
      (∫ z in g.Ω, p z*q z) = ∫ z in g.Ω, p z*r z := by
    apply integral_congr_ae
    filter_upwards with z
    by_cases hz : z ∈ D
    · rw [hq hz]
    rw [hp _ hz,zero_mul,zero_mul]
  rw [he v.2.1 w.2.1 (dx f) (fun z hz => (hv z hz).2.1) (fun _ hz => (hw _ hz).2.1),
    he v.2.2 w.2.2 (dy f) (fun z hz => (hv z hz).2.2) (fun _ hz => (hw _ hz).2.2),
    he _ w.1 f (show ∀ z ∉ D, (g.potential h u*v.1) z = 0 from fun z hz => by
      rw [Pi.mul_apply,(hv z hz).1,mul_zero]) (fun _ hz => (hw _ hz).1),
    he v.1 w.1 f (fun z hz => (hv z hz).1) (fun _ hz => (hw _ hz).1)]
  rfl

end Tangential.ScalarCut
