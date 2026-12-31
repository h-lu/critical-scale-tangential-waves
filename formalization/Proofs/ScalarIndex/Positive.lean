module
public import Proofs.ScalarIndex.Product

/-! The residual is nonnegative on test functions vanishing on the nodal set. -/
@[expose] public noncomputable section
namespace Tangential.ScalarIndex
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open ScalarRow ModeTurns PairSpace PairMode TubeMeasure Reflection ReflectLevel Wall Deformation LevelSplit TubeMoment
open scoped RealInnerProductSpace

variable {g : Geometry} {c : Cells} {h a η t : ℝ} {R u f : Field} {ξ : Line}
  {S : Wall.System g h u} {d : Family g h u R} {b : Setup g h R}
  {w : Double} {v : Jet} {x y : space b} {n : ℕ} {p q : Line}

variable {T s z : ℝ} {r : Line}


lemma estimate (b : Setup g h R) (hq : Scalar g.ell q) (hr : Scalar g.ell r)
    {V : Field} (hv : ContDiffOn ℝ ∞ V g.Ω) :
    (∫ t in TubeWeak.H g, q t * LevelPower.op g h V R (q*r*r) t) +
      (∫ t in TubeWeak.H g, (q*r*r) t * LevelPower.op g h V R q t) ≤
      2 * ∫ t in TubeWeak.H g, (q*r) t * LevelPower.op g h V R (q*r) t := by
  have hp := product hq hr
  have hs := product hp hr
  have h₁ := hq.int (LevelPower.smooth_op b hs hv)
  have h₂ := hs.int (LevelPower.smooth_op b hq hv)
  have h₃ := (hp.int (LevelPower.smooth_op b hp hv)).const_mul 2
  rw [← integral_add h₁ h₂,← integral_const_mul]
  refine integral_mono (h₁.add h₂) h₃ fun t => ?_
  exact sub_nonneg.mp ((mul_nonneg (by norm_num) (sq_nonneg _)).trans_eq
    (identity b hq hr hv t).symm)

lemma positive (S : Wall.System g h u) (a : ℝ) (hq : ScalarRow.Represents x q)
    (hr : Scalar g.ell r) (hp : ScalarRow.Represents y (q*r))
    (he : ∀ z, gap b S a x z = 0) : 0 ≤ gap b S a y y := by
  obtain ⟨z,hz⟩ := ScalarRow.lifted b (product hp.2.1 hr)
  have h₁ := scalar_formula S a hq hz
  have h₂ := scalar_formula S a hz hq
  rw [he z] at h₁
  rw [gap_symm,he z] at h₂
  have hv : ContDiffOn ℝ ∞ (TubeWeak.pot g h u a) g.Ω :=
    (S.smooth.mono subset_closure).sub contDiffOn_const
  have hh := mul_le_mul_of_nonneg_left (estimate b hq.2.1 hr hv) b.pos.le
  rw [scalar_formula S a hp hp]
  linarith only [hh,h₁,h₂]

lemma nodal {d : Family g h u R} (e : Stage d n) (k : Ready g c ξ h u R n)
    {z : space d.tube} (hp : ScalarRow.Represents z p)
    (he : Turns.zeros g.ell e.root ⊆ Turns.zeros g.ell p) :
    0 ≤ gap d.tube d.S (path g h u R n 0) z z := by
  have hq : Scalar g.ell e.root := (e.scalar 0).2.1
  obtain ⟨r,hr,rfl⟩ := divide hp.2.1 hq (fun s => Turns.simple ((e.loop k).nz s))
    (global_zeros d.tube.geo.length hp.2.1 hq he)
  exact positive d.S _ (e.scalar 0) hr hp e.vanish

end Tangential.ScalarIndex
