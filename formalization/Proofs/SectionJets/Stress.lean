module
public import Proofs.SectionJets.Branch
public import Proofs.StressPath.Section

/-! Evaluation of stress at an arbitrary section using tangential jets. -/
@[expose] public noncomputable section
namespace Tangential.SectionJets
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation GrowingFlux AxisLimit Rates

lemma section_value {V : Line} {W : Field} (h : PositiveCell V W) (hV : IsUpper V) (z : ℝ) :
    sectionInt (stressDensity V W) z =
      (∫ s, W (s,z)^3)/6 + (∫ s, W (s,z)*dy (dy W) (s,z))/2 - (∫ s, dy W (s,z)^2)/2 := by
  obtain ⟨hw,hx,hy,hxx,_,hyy⟩ := h.normals hV
  have hd := h.1.1.differentiable (by decide)
  have hh : NormalDecay (dx (W*dx W)) := by
    rw [dx_mul hd (diff_dx h.1.1)]
    exact (hx.prod hx).add (hw.prod hxx)
  have he (s : ℝ) : stressDensity V W (s,z) =
      dx (W*dx W) (s,z)/2 + (W (s,z)^3/6 + W (s,z)*dy (dy W) (s,z)/2) - dy W (s,z)^2/2 := by
    rw [stressDensity,dx_mul hd (diff_dx h.1.1)]
    have hk := congrArg (W (s,z) * ·) (h.1.2 (s,z))
    simp only [lap,Pi.mul_apply,Pi.add_apply] at hk ⊢
    linarith only [hk]
  have h0 := (hw.prod hx).integral_dx hh (hd.mul (diff_dx h.1.1)) z
  have h1 : Integrable (fun s => W (s,z)^3/6) := (hw.cube.div 6).slice z
  have h2 : Integrable (fun s => W (s,z)*dy (dy W) (s,z)/2) :=
    ((hw.prod hyy).div 2).slice z
  have h3 : Integrable (fun s => W (s,z)^3/6 + W (s,z)*dy (dy W) (s,z)/2) := h1.add h2
  have h4 : Integrable (fun s => dx (W*dx W) (s,z)/2 +
      (W (s,z)^3/6 + W (s,z)*dy (dy W) (s,z)/2)) := ((hh.div 2).slice z).add h3
  unfold sectionInt at h0 ⊢
  simp_rw [he]
  rw [integral_sub h4 ((hy.sq.div 2).slice z),
    integral_add ((hh.div 2).slice z) h3,integral_div,h0,zero_div,zero_add,
    integral_add h1 h2,integral_div,integral_div,integral_div]

end Tangential.SectionJets
