module
public import Proofs.IndexBlock.Join

/-! Exact pullback of interval energies under translation and isotropic dilation in two dimensions. -/
@[expose] public noncomputable section
namespace Tangential.IndexBlock
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild IndexDir IndexCut

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {u v f W U Y V : Field} {i j m : ℕ} {C B T M K R l ε e z : ℝ} {χ ζ : Line}

def coords (r a : ℝ) (x : Pt) : Pt := (r*x.1,r*x.2+a)
def pull (r a : ℝ) : Field →ₗ[ℝ] Field where
  toFun f := f ∘ coords r a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma smooth_coords (r a : ℝ) : ContDiff ℝ ∞ (coords r a) := by unfold coords; fun_prop

lemma undo (hr : 0 < r) (a : ℝ) (x : Pt) :
    coords r⁻¹ (-(r⁻¹*a)) (coords r a x) = x := by
  ext <;> simp [coords,mul_add,hr.ne']

lemma redo (hr : 0 < r) (a : ℝ) (x : Pt) :
    coords r a (coords r⁻¹ (-(r⁻¹*a)) x) = x := by
  ext <;> simp [coords,mul_add,hr.ne']

lemma home (hr : 0 < r) (a : ℝ) : MeasurableEmbedding (coords r a) :=
  (move_embedding a).comp (WholeGap.home hr).measurableEmbedding

lemma in_band (hr : 0 < r) : coords r a x ∈ band R ↔ x ∈ band (R/r) := by
  simp only [band,mem_ofPred_eq,coords,abs_mul,abs_of_pos hr,lt_div_iff₀' hr]

lemma in_rect (hr : 0 < r) :
    coords r a x ∈ rect R (r*b+a) (r*z+a) ↔ x ∈ rect (R/r) b z := by
  simp only [rect,mem_ofPred_eq,band,coords,abs_mul,abs_of_pos hr,lt_div_iff₀' hr,mem_Ioo,add_lt_add_iff_right,
    mul_lt_mul_iff_right₀ hr]

lemma measure (hr : 0 < r) (a : ℝ) {S : Set Pt} (hS : MeasurableSet S) :
    Measure.map (coords r a) (volume.restrict (coords r a ⁻¹' S)) =
      ENNReal.ofReal (r^2)⁻¹ • volume.restrict S := by
  rw [← Measure.restrict_map (home hr a).measurable hS,
    show coords r a = move a ∘ WholeGap.scale r from rfl,
    ← Measure.map_map (move_embedding _).measurable (show Measurable (WholeGap.scale r) from (WholeGap.home hr).measurable),
    WholeGap.jacobian hr,Measure.map_smul,(move_preserving a).map_eq,Measure.restrict_smul]
  exact (move_embedding _).measurable.aemeasurable

lemma integral (hr : 0 < r) (a : ℝ) {S : Set Pt} (hS : MeasurableSet S) (f : Field) :
    (∫ x in coords r a ⁻¹' S, r^2 * f (coords r a x)) = ∫ x in S, f x := by
  have he := (home hr a).integral_map (μ:=volume.restrict (coords r a ⁻¹' S)) f
  rw [measure hr a hS,integral_smul_measure,ENNReal.toReal_ofReal (by positivity),smul_eq_mul] at he
  rw [integral_const_mul,← he,mul_inv_cancel_left₀ (by positivity)]

lemma dx_pull (r a : ℝ) (f : Field) (x : Pt) :
    dx (pull r a f) x = r * dx f (coords r a x) :=
  deriv_comp_mul_left r (fun z => f (z,r*x.2+a)) x.1

lemma dy_pull (r a : ℝ) (f : Field) (x : Pt) :
    dy (pull r a f) x = r * dy f (coords r a x) := by
  change deriv (fun z => f (r*x.1,r*z+a)) x.2 = _
  rw [deriv_comp_mul_left r (fun z => f (r*x.1,z+a)),
    deriv_comp_add_const (fun z => f (r*x.1,z)) a]
  rfl

namespace Data

def zoom (p : Data) (r a : ℝ) : Data :=
  ⟨p.outer/r,p.inner/r,p.mx ∘ coords r a,p.my ∘ coords r a,
    fun x => r^2 * p.lo (coords r a x),fun x => r^2 * p.hi (coords r a x)⟩

lemma zoom_E (p : Data) (r a : ℝ) (V f : Field) :
    (p.zoom r a).E (fun x => r^2*V (coords r a x)) (pull r a f) =
      (fun x => r^2 * p.E V f (coords r a x)) := by
  ext x
  rw [E,dx_pull,dy_pull,E]
  simp only [zoom,Function.comp_apply,show pull r a f x = f (coords r a x) from rfl]
  ring

variable {p : Data}

lemma upper_zoom (hr : 0 < r) (h : (p.zoom r a).Upper b z n) :
    p.Upper (r*b+a) (r*z+a) n := by
  obtain ⟨L,hL⟩ := h
  refine ⟨L.comp (pull r a),fun f hf hi he => ?_⟩
  have hd : ContDiffOn ℝ ∞ (pull r a f) (band (p.zoom r a).outer) :=
    hf.comp (smooth_coords r a).contDiffOn (fun _ hx => (in_band hr).mpr hx)
  let S := rect p.outer (r*b+a) (r*z+a)
  have hs : MeasurableSet S := (rect_open ..).measurableSet
  have hp : coords r a ⁻¹' S = rect (p.zoom r a).outer b z := Set.ext fun _ => in_rect hr
  have hi' : Integrable (p.E p.lo f) (Measure.map (coords r a)
      (volume.restrict (coords r a ⁻¹' S))) := by
    rw [measure hr _ hs]; exact hi.smul_measure ENNReal.ofReal_ne_top
  have hk := (hi'.comp_measurable (home hr a).measurable).const_mul (r^2)
  have hq : (p.zoom r a).E (p.zoom r a).lo (pull r a f) =
      fun x => r^2 * p.E p.lo f (coords r a x) := p.zoom_E r a p.lo f
  specialize hL _ hd (by rw [hq,← hp]; exact hk) he
  rw [hq,← hp,integral hr _ hs] at hL
  exact hL

end Data

end Tangential.IndexBlock
