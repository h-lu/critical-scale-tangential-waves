module
public import Proofs.ModeBounds.Rate

/-! Fast variables in the same order as the cell. The rate for a mixed derivative may vary with its orders. -/
@[expose] public noncomputable section
namespace Tangential.ModeBounds
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection TubeSource TubeWeak ReflectLift Rates ModeDecay
open _root_.Tangential.Geometry

variable {g : Geometry} {h c C η a b K y s : ℝ} {f r R V : Field}
  {l : Steps} {F G H U T W : Solutions} {A : ℝ → Field} {cell : Cells}

def point (h : ℝ) (p : Pt) : Pt := (h*p.2,p.1)
def fast (h : ℝ) (f : Field) : Field := f ∘ point h

lemma smooth (hf : ContDiff ℝ ∞ f) (h : ℝ) : ContDiff ℝ ∞ (fast h f) :=
  hf.comp ((contDiff_const.mul contDiff_snd).prodMk contDiff_fst)

lemma dx_fast (h : ℝ) (f : Field) : dx (fast h f) = fast h (dy f) := rfl

lemma dy_fast (hf : ContDiff ℝ ∞ f) (h : ℝ) : dy (fast h f) = h • fast h (dx f) := by
  funext p
  have ht : HasDerivAt (fun z : ℝ => h*z) h p.2 := by
    simpa using (hasDerivAt_id' p.2).const_mul h
  exact ((slice_x (hf.differentiable (by simp)) (point h p)).comp p.2 ht).deriv.trans (mul_comm ..)

lemma dyy_fast (hf : ContDiff ℝ ∞ f) (h : ℝ) :
    dy (dy (fast h f)) = h^2 • fast h (dx (dx f)) := by
  rw [dy_fast hf,dy_smul,dy_fast (dx_smooth hf),smul_smul,sq]

lemma physical_fast (hh : 0 < h) (f : Field) : SectionCut.physical h (fast h f) = f := by
  funext p
  simp only [SectionCut.physical,fast,Function.comp_apply,point,mul_div_cancel₀ _ hh.ne']

lemma fast_mixed (hh : 0 < h) (hf : ContDiff ℝ ∞ f) (i j : ℕ) (p : Pt) :
    |mixed (fast h f) i j p| = h^j * |mixed f j i (point h p)| := by
  have he := SectionCut.physical_mixed (smooth hf h) hh j i (h*p.2) p.1
  rw [physical_fast hh,mul_div_cancel_left₀ _ hh.ne'] at he
  exact he.symm

lemma section_jets (hb : ∀ n, Setup g (l n) (T n))
    (hr : g.Sections cell A l U T) : Jets (fun n => fast (l n) (T n)) := by
  apply SectionJets.ordered (fun n => smooth (TubeLap.base (hb n)).smooth _)
  intro i j
  obtain ⟨a,C,ha,hC,he⟩ := hr.2.1 j i
  refine ⟨a,C,ha,hC,?_⟩
  filter_upwards [he] with n hn p
  rw [fast_mixed (hb n).pos (TubeLap.base (hb n)).smooth]
  exact hn _ _

lemma unscale (hl : ∀ n, 0 < l n) (hf : Fall (fun n => fast (l n) (F n))) :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ᶠ n in atTop, ∀ p, |F n p| ≤ C * exp (-a * |p.2|) := by
  obtain ⟨a,C,ha,hC,he⟩ := hf
  refine ⟨a,C,ha,hC,?_⟩
  filter_upwards [he] with n hn p
  rw [← physical_fast (hl n) (F n)]
  exact hn (p.2,p.1/l n)

end Tangential.ModeBounds
