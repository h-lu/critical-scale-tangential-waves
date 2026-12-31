module
public import Proofs.Wall.Equation

/-! Horizontal translation on the open half-plane is an isometry on
the mass space. Mathlib's continuous pullback theorem gives strong
continuity, including at profiles with arbitrary boundary trace. -/
@[expose] public noncomputable section
namespace Tangential.Wall.Flat
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

def D : Set Pt := {p | 0 < p.2}
lemma opened : IsOpen D := isOpen_lt continuous_const continuous_snd
abbrev M := H D
abbrev V := graph D
abbrev j := J D
abbrev x := X D
abbrev y := Y D

def slide (t : ℝ) (p : Pt) : Pt := (p.1+t,p.2)
lemma slide_mem (t : ℝ) (p : Pt) : slide t p ∈ D ↔ p ∈ D := Iff.rfl
@[simp] lemma slide_zero (p : Pt) : slide 0 p = p := by simp [slide]
@[simp] lemma slide_add (s t : ℝ) (p : Pt) : slide s (slide t p) = slide (s+t) p := by
  simp [slide,add_comm s t,add_assoc]

lemma preserves (t : ℝ) : MeasurePreserving (slide t) (μ D) (μ D) := by
  have he : slide t = (fun p => p+((t,0):Pt)) := by ext <;> simp [slide]
  have hp : MeasurePreserving (slide t) volume volume := he.symm ▸ measurePreserving_add_right _ _
  exact hp.restrict_preimage opened.measurableSet

def T (t : ℝ) : M →ₗᵢ[ℝ] M := Lp.compMeasurePreservingₗᵢ ℝ (slide t) (preserves t)

lemma T_ae (t : ℝ) (u : M) : ⇑(T t u) =ᵐ[μ D] u ∘ slide t :=
  Lp.coeFn_compMeasurePreserving u (preserves t)

lemma T_rep {u : M} {f : Field} (hu : ⇑u =ᵐ[μ D] f) (t : ℝ) :
    ⇑(T t u) =ᵐ[μ D] f ∘ slide t :=
  (T_ae t u).trans (hu.comp_tendsto (preserves t).quasiMeasurePreserving.tendsto_ae)

@[simp] lemma T_zero (u : M) : T 0 u = u := by
  apply Lp.ext
  simpa only [Function.comp_def,slide_zero] using T_ae 0 u

lemma T_add (s t : ℝ) (u : M) : T s (T t u) = T (s+t) u := by
  apply Lp.ext
  refine (T_rep (T_ae t u) s).trans ?_
  simpa only [Function.comp_def,slide_add,add_comm t s] using (T_ae (s+t) u).symm

lemma adj (s : ℝ) (u v : M) : ⟪T s u,v⟫ = ⟪u,T (-s) v⟫ := by
  have hh := (T (-s)).inner_map_map (T s u) v
  rwa [T_add,neg_add_cancel,T_zero,eq_comm] at hh

lemma T_cont (u : M) : Continuous (fun t => T t u) := by
  let F : C(ℝ × Pt,Pt) := ⟨fun p => slide p.1 p.2,by unfold slide; fun_prop⟩
  exact (continuous_const (y:=u)).compMeasurePreservingLp F.curry.continuous
    (μ:=μ D) preserves (by norm_num)

lemma slide_smooth (t : ℝ) : ContDiff ℝ ∞ (slide t) := by unfold slide; fun_prop

lemma dx_slide (t : ℝ) (f : Field) : dx (f ∘ slide t) = dx f ∘ slide t := by
  ext p
  simp only [dx,Function.comp_apply,slide]
  exact deriv_comp_add_const (fun r => f (r,p.2)) t p.1

lemma dy_slide (t : ℝ) (f : Field) : dy (f ∘ slide t) = dy f ∘ slide t := rfl

end Tangential.Wall.Flat
