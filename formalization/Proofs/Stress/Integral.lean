module
public import Proofs.Pulse.Ends

/-! Normal integration for rapidly decreasing smooth fields. Uniform
normal integrability makes differentiation valid on the entire z axis. -/
@[expose] public noncomputable section
namespace Tangential
open MeasureTheory Filter Set
open scoped ContDiff Topology
variable {f g : Field} {V : Line}

def sectionInt (f : Field) : Line := fun z => ∫ s, f (s,z)

namespace NormalDecay

lemma add (hf : NormalDecay f) (hg : NormalDecay g) : NormalDecay (f+g) :=
  ⟨hf.1.add hg.1,hf.2.add hg.2⟩
lemma sub (hf : NormalDecay f) (hg : NormalDecay g) : NormalDecay (f-g) :=
  ⟨hf.1.sub hg.1,hf.2.sub hg.2⟩
lemma mul_left (hf : NormalDecay f) (hg : NormalBound g) : NormalDecay (g*f) :=
  ⟨hg.1.mul hf.1,hg.2.mul_rapid hf.2⟩
lemma mul (hf : NormalDecay f) (hg : NormalBound g) : NormalDecay (f*g) :=
  mul_comm g f ▸ hf.mul_left hg
lemma prod (hf : NormalDecay f) (hg : NormalDecay g) : NormalDecay (f*g) := hf.mul hg.bound
lemma scale (hf : NormalDecay f) (c : ℝ) : NormalDecay (fun x => c*f x) :=
  hf.mul_left (g := fun _ => c) (NormalBound.bounded continuous_const (B := |c|) (fun _ => le_rfl))
lemma div (hf : NormalDecay f) (c : ℝ) : NormalDecay (fun x => f x/c) := by
  simp only [div_eq_mul_inv]
  exact hf.mul (g := fun _ => c⁻¹) (NormalBound.bounded continuous_const (B := |c⁻¹|) (fun _ => le_rfl))
lemma sq (hf : NormalDecay f) : NormalDecay (fun x => f x^2) := by
  simp only [pow_two]
  exact hf.prod hf
lemma cube (hf : NormalDecay f) : NormalDecay (fun x => f x^3) := by
  simp only [pow_succ,pow_zero,one_mul]
  exact (hf.prod hf).prod hf

lemma slice (hf : NormalDecay f) (z : ℝ) : Integrable (fun s => f (s,z)) := by
  obtain ⟨C,_,hC⟩ := hf.2 1 one_pos
  apply ((exp_abs_int zero_lt_one).const_mul C).mono'
    (hf.1.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  filter_upwards with s
  exact hC () (s,z)

lemma integral_dx (hf : NormalDecay f) (hg : NormalDecay (dx f)) (hd : Differentiable ℝ f)
    (z : ℝ) : sectionInt (dx f) z = 0 :=
  integral_eq_zero_of_hasDerivAt_of_integrable (fun s => slice_x hd (s,z))
    (hg.slice z) (hf.slice z)

lemma integral_deriv (hf : NormalDecay f) (hg : NormalDecay g)
    (hd : ∀ s z, HasDerivAt (fun t => f (s,t)) (g (s,z)) z) (z : ℝ) :
    HasDerivAt (sectionInt f) (sectionInt g z) z := by
  obtain ⟨C,_,hC⟩ := hg.2 1 one_pos
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun z s => f (s,z)) (F' := fun z s => g (s,z)) (x₀ := z) univ_mem
    (Eventually.of_forall fun t => (hf.slice t).aestronglyMeasurable) (hf.slice z)
    (hg.slice z).aestronglyMeasurable (Eventually.of_forall fun s t _ => hC () (s,t))
    ((exp_abs_int one_pos).const_mul C) (Eventually.of_forall fun s t _ => hd s t)).2

lemma integral_dy (hf : NormalDecay f) (hg : NormalDecay (dy f)) (hd : Differentiable ℝ f)
    (z : ℝ) : HasDerivAt (sectionInt f) (sectionInt (dy f) z) z :=
  hf.integral_deriv hg (fun s t => slice_y hd (s,t)) z

lemma int_add (hf : NormalDecay f) (hg : NormalDecay g) (z : ℝ) :
    sectionInt (f+g) z = sectionInt f z + sectionInt g z := integral_add (hf.slice z) (hg.slice z)
lemma int_sub (hf : NormalDecay f) (hg : NormalDecay g) (z : ℝ) :
    sectionInt (f-g) z = sectionInt f z - sectionInt g z := integral_sub (hf.slice z) (hg.slice z)

end NormalDecay

lemma PositiveCell.normal_decay (h : PositiveCell V f) (hV : IsUpper V) :
    NormalDecay f := NormalDecay.of_higher (h.higher hV 0)

lemma PositiveCell.normals (h : PositiveCell V f) (hV : IsUpper V) :
    NormalDecay f ∧ NormalDecay (dx f) ∧ NormalDecay (dy f) ∧
      NormalDecay (dx (dx f)) ∧ NormalDecay (dx (dy f)) ∧ NormalDecay (dy (dy f)) := by
  have h2 := h.higher hV 2
  exact ⟨h.normal_decay hV,NormalDecay.of_higher h2.2.1,NormalDecay.of_higher h2.2.2,
    NormalDecay.of_higher h2.2.1.2.1,NormalDecay.of_higher h2.2.2.2.1,
    NormalDecay.of_higher h2.2.2.2.2⟩

end Tangential

