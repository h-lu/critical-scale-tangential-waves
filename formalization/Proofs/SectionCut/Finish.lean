module
public import Proofs.SectionCut.Normalize

/-! A smooth weighted section in fast coordinates with uniform bounds and a prescribed tail of exact formulas. -/
@[expose] public noncomputable section
namespace Tangential.SectionCut
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open SectionSample SectionBlend SectionJets Deformation Rates GrowingFlux

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {h a : Steps}
  {u F : Solutions} {B y : ℝ} {N : ℕ → ℕ} {W R : Field}

def finish (g : Geometry) (h : ℝ) (f : Field) := jac g h * unitize (cut h f)

theorem finish_control (hc : c.Planar) (hg : g.Admissible) (hu : g.Upper c A)
    (hB : 0 < B) (hs : g.SequenceBound A B h u) (hf : Raw g c A h u F) :
    ∃ G : Solutions, (∃ d > 0, Control (-d) G) ∧ ∀ᶠ n in atTop, G n = finish g (h n) (F n) := by
  have he := (hs.1.eventually (valid hg)).and (length_lower hc hg hu hB hs hf)
  obtain ⟨M,hM⟩ := eventually_atTop.mp he
  let j (n : ℕ) := max n M
  have hk n := hM (j n) (le_max_right ..)
  have hv n := (hk n).1
  obtain ⟨d,hd,hD⟩ := hf.decay
  have hb : Control (-d) (F ∘ j) :=
    hD.localize fun n _ => ⟨j n,EventuallyEq.rfl⟩
  have hn := unitize_control hd (cut_control hv hb) (cut_rapid hv hd hb) (fun n => (hk n).2)
  refine ⟨fun n => finish g (h (j n)) (F (j n)),⟨d,hd,(jac_control hg hv).mul hn⟩,?_⟩
  filter_upwards [eventually_ge_atTop M] with n hh
  simp only [j,max_eq_left hh]

lemma finish_period {h : ℝ} {f : Field} (hg : g.Admissible) (hh : 0 < h)
    (hf : Period f (g.ell/h)) : Period (finish g h f) (g.ell/h) := by
  have hu : Period (unitize (cut h f)) (g.ell/h) := by
    rw [Period,unitize_shift,cut_shift,hf]
  funext p
  have he := congrFun hu p
  change jac g h (p.1,p.2+g.ell/h) * shift (unitize (cut h f)) (g.ell/h) p = _
  rw [he]
  have hj : jac g h (p.1,p.2+g.ell/h) = jac g h p := by
    simp only [jac,deviation,mul_add,mul_div_cancel₀ _ hh.ne',hg.frame.curvature_period _]
  rw [hj]
  rfl

lemma finish_off {h : ℝ} {p : Pt} (g : Geometry) (f : Field) (hp : 1 < |√h*p.1|) :
    finish g h f =ᶠ[𝓝 p] 0 := by
  filter_upwards [cut_off f hp] with q hq
  simp only [finish,Pi.mul_apply,unitize,hq,Pi.zero_apply,mul_zero]

end Tangential.SectionCut
