module
public import Proofs.WaveCut.Integral

/-! Preservation of strict negative directions under a controlled increase of threshold. -/
@[expose] public noncomputable section
namespace Tangential.WaveCut
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild CylPath CylStrip TubeMeasure WaveTube WaveTrial

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {M V f u v w F G : Field} {C B D T L R e ε l μ γ : ℝ} {p : Pt} {i j : ℕ}

variable {k : ℕ} {m θ : ℝ}


variable (z : Circuit d h 1 I n) (hv : Guard d h I δ C)
  (S : CylForm.System c (g.ell/h) (met d h 1) (pot d h 1 I δ))
  (U : Wall.System g h (state d h I δ))

def BelowC (T : ℝ) (M V : Field) (l : ℝ) :=
  Below (CellForm (some T)) (CylForm.mass T M) (CylForm.form T M V) l

include z hv S U

lemma down_below (hm : Budget k h l m) (hf : Smooth (g.ell/h) f)
    (hl : BelowC (g.ell/h) (met d h 1) (pot d h 1 I δ) l (jet f)) :
    g.BelowLevel h (state d h I δ) m (jet (down g k h f)) := by
  have ht := down_test z k hf
  have hj := Wall.test_form d.geo.isOpen ⟨_,ht⟩
  apply (domain_below U (f:=down g k h f) hj).mpr
  have he := (cylinder_below S hl.1).mp hl
  apply lt_of_le_of_lt _ (mul_neg_of_pos_of_neg (sq_pos_of_pos z.pos) he)
  apply into_domain ⟨d.geo,z.pos⟩ (domain_integral U (f:=down g k h f) hj m).1
    (cylinder_integral S hl.1 l).1
  · intro x hx
    exact pcost_zero ((support k hf).vanish ⟨d.geo,z.pos⟩ z.valid.2.2.1 hx.2) _ _ _
  · intro x hx
    have ha : x ∉ WaveTube.strip g h := fun hu => hx.2 (tile_iff.mpr ⟨hx.1,hu⟩)
    have hc := lt_of_not_ge (mt (near (x:=x) z.valid) ha)
    have hp := hv.cylinder x (by linarith)
    exact mul_nonneg (S.pos _).le (nonneg_cost (show l ≤ pot d h 1 I δ x by
      linarith only [hp,hm.cap,hm.inc]) _ _)
  exact fun x hx => down_local z hv hm hf (S.pos _) hx

lemma up_below (hm : Budget k h l m) (hf : ContDiffOn ℝ ∞ f g.Ω)
    (hl : g.BelowLevel h (state d h I δ) l (jet f)) :
    BelowC (g.ell/h) (met d h 1) (pot d h 1 I δ) m (jet (up g k h f)) := by
  have hj := (up_strip z k hf).core.form z.length
  apply (cylinder_below S hj).mpr
  have he := (domain_below U hl.1).mp hl
  apply neg_of_mul_neg_right _ (sq_nonneg h)
  apply lt_of_le_of_lt _ he
  apply into_cylinder ⟨d.geo,z.pos⟩ (domain_integral U hl.1 l).1
    (cylinder_integral S hj m).1
  · intro x hx
    have hp := hv.domain x (subset_closure hx.1) (outer_zone z hx.2)
    exact pcost_nonneg (show l ≤ potential d h I δ x by linarith only [hp,hm.inc,hm.cap]) _ _
  · intro x hx
    have ha : x ∉ WaveTube.strip g h := fun hu => hx.2 (tile_iff.mpr ⟨hx.1,hu⟩)
    rw [ccost,zero_cost (up_zero z k ha f),mul_zero]
  exact fun x hx => up_local z hv hm hf hx

end Tangential.WaveCut
