module
public import Proofs.Form.Mass

/-! Admissibility and flux control of weighted deficit variations. -/
@[expose] public noncomputable section
namespace Tangential
open MeasureTheory Filter Set
open scoped Topology ContDiff
variable {t : Option ℝ} {V p : Line} {d : ℝ} {W f g : Field}

def FirstLocalized (t : Option ℝ) (f : Field) :=
  Differentiable ℝ f ∧ Localized t f ∧ Localized t (dx f) ∧ Localized t (dy f)

namespace FirstLocalized
variable (hf : FirstLocalized t f)
include hf

lemma mul (hg : FirstLocalized t g) : FirstLocalized t (f*g) := by
  refine ⟨hf.1.mul hg.1,hf.2.1.mul hg.2.1.1,?_,?_⟩
  · rw [dx_mul hf.1 hg.1]
    exact (hf.2.2.1.mul hg.2.1.1).add (hf.2.1.mul hg.2.2.1.1)
  · rw [dy_mul hf.1 hg.1]
    exact (hf.2.2.2.mul hg.2.1.1).add (hf.2.1.mul hg.2.2.2.1)

lemma confined : Confined (region t) (jet f) :=
  hf.2.1.confined hf.2.2.1 hf.2.2.2

lemma x_zero : ∫ x in region t, dx f x = 0 :=
  region_dx_zero hf.1 hf.2.1.integrable hf.2.2.1.integrable

lemma y_zero (ha : Allowed t f) : ∫ x in region t, dy f x = 0 :=
  region_dy_zero hf.1 ha hf.2.1.integrable hf.2.2.2.integrable

lemma div_zero (hg : FirstLocalized t g) (ha : Allowed t g) :
    ∫ x in region t, 2*(dx f x + dy g x) = 0 := by
  rw [integral_const_mul,integral_add hf.2.2.1.integrable hg.2.2.2.integrable,
    hf.x_zero,hg.y_zero ha]
  norm_num

end FirstLocalized

namespace Weight
variable (h : Weight t p d)
include h

lemma first (hf : Rates.Higher Rates.Rapid 1 (fun _ : Unit => f)) :
    FirstLocalized t (transverse p * f) := by
  have h0 : NormalDecay f := NormalDecay.of_higher hf
  have h1 : NormalDecay (dx f) := NormalDecay.of_higher (n := 0) hf.2.1
  have h2 : NormalDecay (dy f) := NormalDecay.of_higher (n := 0) hf.2.2
  refine ⟨h.diff.mul (hf.diff ()),h.localized h0,?_,?_⟩
  · rw [dx_mul h.diff (show Differentiable ℝ f from hf.diff ()),dx_transverse,zero_mul,zero_add]
    exact h.localized h1
  · rw [dy_mul h.diff (show Differentiable ℝ f from hf.diff ())]
    exact (h.der_localized h0).add (h.localized h2)

lemma form (hw : PositiveCell V W) (hV : IsUpper V) (ha : Allowed t W) :
    CellForm t (jet (transverse p * W)) :=
  jet_form (h.reg.mul (hw.1.1.of_le (by decide))) (h.allowed.mul ha)
    (h.first (hw.higher hV 1)).confined

end Weight

def fluxX (p : Line) (W : Field) := (transverse p * W) * (transverse p * dx W)
def fluxY (p : Line) (W : Field) := (transverse p * W) * (transverse p * dy W)

lemma flux_eq (h : Weight t p d) (hw : ContDiff ℝ 2 W) (x : Pt) :
    dx (fluxX p W) x + dy (fluxY p W) x =
    transverse p x ^ 2 * (dx W x ^ 2 + dy W x ^ 2 + W x * lap W x) +
      2*transverse p x*dy (transverse p) x*W x*dy W x := by
  have hd := hw.differentiable (by decide)
  unfold fluxX fluxY lap
  rw [dx_mul (h.diff.mul hd) (h.diff.mul (diff_dx hw)),
    dy_mul (h.diff.mul hd) (h.diff.mul (diff_dy hw)),dx_mul h.diff hd,
    dx_mul h.diff (diff_dx hw),dy_mul h.diff hd,dy_mul h.diff (diff_dy hw),dx_transverse]
  simp only [Pi.add_apply,Pi.mul_apply,Pi.zero_apply]; ring

lemma Weight.flux (h : Weight t p d) (hw : PositiveCell V W) (hV : IsUpper V) (ha : Allowed t W) :
    FirstLocalized t (fluxX p W) ∧ FirstLocalized t (fluxY p W) ∧ Allowed t (fluxY p W) := by
  have hh := hw.higher hV 2
  have h0 := h.first (f := W) hh.1
  exact ⟨h0.mul (h.first (f := dx W) hh.2.1),h0.mul (h.first (f := dy W) hh.2.2),
    (h.allowed.mul ha).mul (h.allowed.mul (ha.dy (hw.1.1.differentiable (by decide))))⟩

end Tangential

