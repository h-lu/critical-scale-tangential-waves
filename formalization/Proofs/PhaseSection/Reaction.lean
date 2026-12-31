module
public import Proofs.PhaseSection.System

/-! The potential has zero bracket with the profile. Only the differentiated force contributes. -/
@[expose] public noncomputable section
namespace Tangential.PhaseSection
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PhasePath PhaseOrbit PhaseBuild PhaseInterior PhaseBracket PhaseLine PhaseBound
open PhaseDecay hiding wave
open PhaseFlux PhaseUpper PhaseAverage

variable {g : Geometry} {c : Cells} {A : ℝ → Field}
  {I t s y ρ : ℝ} {x : WPoint} {q p : Point} {Z : Pt} {n m : ℕ}
  {U : Set Point} {u v w : Data} {F G : ℝ → Data} {f : Profile}

lemma line_profile (hf : DifferentiableAt ℝ f x) (v : WPoint) :
    HasDerivAt (fun r : ℝ => f (x + r • v)) (fderiv ℝ f x v) 0 := by
  have hd : HasDerivAt (fun r : ℝ => x + r • v) v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
  have hh : DifferentiableAt ℝ f (x + (0:ℝ) • v) := by simpa using hf
  have he := hh.hasFDerivAt.comp_hasDerivAt _ hd
  rw [zero_smul,add_zero] at he
  exact he

lemma insert_eq (p q : Point) (r s : ℝ) :
    (p.1,p.2.1,s,p.2.2) + r • insert q =
      ((p+r • q).1,(p+r • q).2.1,s,(p+r • q).2.2) := by
  simp [insert]

variable (d : Built g c A I)

def multiplier (t : ℝ) (p : Point) (s : ℝ) :=
  metric d t p s * (2 * state d t p s - 2 * pos d t p s)

lemma load_d (ht : d.Valid t) (hp : p ∈ interior g c) (hq : q.1 = 0) (hr : q.2.1 = 0) (s : ℝ) :
    HasDerivAt (fun r : ℝ => load d t (p+r • q) s)
      (multiplier d t p s * step q (pos d t) p s) 0 := by
  have hu := line (u:=pos d t) (profile d ht) hp q s
  have he := (((hu.const_mul (state d t p s)).const_mul 2).sub
    (hu.fun_mul hu)).const_mul (metric d t p s)
  convert he using 1
  · funext r
    simp only [load,PhaseLaw.potential,Pi.mul_apply,Pi.sub_apply,Pi.smul_apply,
      smul_eq_mul,fixed_metric d t p q hq hr,fixed_state d t p q hq hr]
  simp only [zero_smul,add_zero,multiplier]
  ring

lemma accel_d (ht : d.Valid t) (hp : p ∈ interior g c) (hq : q.1 = 0) (hr : q.2.1 = 0)
    (hd : DifferentiableAt ℝ (PhaseDefect.physical d t) (p.1,p.2.1,s,p.2.2)) :
    step q (accel d t) p s = multiplier d t p s * step q (pos d t) p s -
      fderiv ℝ (PhaseDefect.physical d t) (p.1,p.2.1,s,p.2.2) (insert q) := by
  apply (line (accel_family d ht) hp q s).unique
  refine ((load_d d ht hp hq hr s).sub (line_profile hd (insert q))).congr_of_eventuallyEq ?_
  have hc : ContinuousAt (fun r : ℝ => p+r • q) 0 := by fun_prop
  filter_upwards [hc.eventually ((opened d.geo c).mem_nhds
    (show p + (0:ℝ) • q ∈ interior g c by simpa))] with r h
  simp only [Pi.sub_apply,insert_eq,force_eq d ht h,sub_sub_cancel]

lemma cancel (ht : d.Valid t) (hp : p ∈ interior g c)
    (hd : DifferentiableAt ℝ (PhaseDefect.physical d t) (p.1,p.2.1,s,p.2.2)) :
    bracket (pos d t) (accel d t) p s =
      step ey (pos d t) p s * fderiv ℝ (PhaseDefect.physical d t)
        (p.1,p.2.1,s,p.2.2) (insert ex) -
      step ex (pos d t) p s * fderiv ℝ (PhaseDefect.physical d t)
        (p.1,p.2.1,s,p.2.2) (insert ey) := by
  rw [PhaseBracket.value,accel_d d ht hp (q:=ey) rfl rfl hd,
    accel_d d ht hp (q:=ex) rfl rfl hd]
  ring

end Tangential.PhaseSection
