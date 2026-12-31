module
public import Proofs.Twist.Moment

/-! Every bounded eigenfunction and all its derivatives have every
exponential decay rate in the normal coordinate. In Core 0 the shift
condition is the identity and imposes no tangential restriction. -/
@[expose] public noncomputable section
namespace Tangential.Twist
open Set Floquet MeasureTheory Rates
open scoped ContDiff
variable {c : Cells} {U W f : Field} {T β a : ℝ} {u v : CField}

def RapidField (v : CField) : Prop :=
  Core 0 (Complex.re ∘ v) ∧ Core 0 (Complex.im ∘ v)

lemma rapid_solution (hc : c.Lines) (hw : Wave c.upper W T)
    (hr : ContDiff ℝ 2 f) (hb : BoundedField f)
    (he : ∀ p, lap f p = (2*c.U W p-a)*f p) : Core 0 f := by
  let V : Field := fun p => 2*c.U W p-a
  have hW := hw.1.core hc.isUpper hw.2.2.1
  have hu : ContDiff ℝ ∞ (c.U W) := (hc.isUpper.smooth.comp contDiff_fst).sub hW.smooth
  have hv : ContDiff ℝ ∞ V := (contDiff_const.mul hu).sub contDiff_const
  have ha : ContDiff ℝ ∞ (fun p : ℂ × ℝ => V (coord p.1)*p.2) :=
    (hv.comp (coord.contDiff.comp contDiff_fst)).mul contDiff_snd
  have hs := semilinear_smooth hr ha (fun z => he _)
  obtain ⟨C,hC⟩ := hb
  obtain ⟨D,hD⟩ := hw.1.2.1
  have hn : 0 ≤ C := (abs_nonneg _).trans (hC 0 trivial)
  have hl (p : Pt) : |p.1| ≤ V p + (2*D+a) := by
    simp only [V,Cells.U,Pi.sub_apply,liftLine]
    linarith only [le_abs_self (W p),hD p trivial,hc.isUpper.above p.1,abs_nonneg p.1]
  have hg (n : ℕ) : Higher Growth n (fun _ : Unit => V) :=
    Higher.sub Growth.sub (Higher.mul Growth.add Growth.mul (higher_const Unit 2 n)
      (Higher.sub Growth.sub (Rates.upper Unit hc.isUpper n)
        (Higher.map (fun _ h => h.growth) (hW.high n)))) (higher_const Unit a n)
  have hh (n : ℕ) := Tail.higher (F:=fun _ : Unit => f) (V:=fun _ => V)
    (le_refl 0) (show 0 < C+1 by positivity) (fun _ => hs)
    (fun _ p => by simpa using (hC p trivial).trans (le_add_of_nonneg_right zero_le_one))
    (fun _ => funext he) (fun _ => hl) hg n
  refine ⟨shift_zero _,fun n => Higher.map (fun _ h => ?_) (hh n)⟩
  simpa only [Tilted,TangentialBound,Rapid,Bound,zero_mul,add_zero] using h

lemma rapid_mode (hc : c.Lines) (hw : Wave c.upper W T) (h : TwistEquation T β (c.U W) a v) :
    RapidField v := by
  obtain ⟨r⟩ := resolution hc hw.1 hw.2.1 hw.2.2.1 β
  obtain ⟨B,hB⟩ := r.bounded h
  obtain ⟨hr,_,_,he,hg⟩ := equation_iff.mp h
  exact ⟨rapid_solution hc hw (cont_re hr) ⟨B,fun x _ => (Complex.abs_re_le_norm _).trans (hB x)⟩ he,
    rapid_solution hc hw (cont_im hr) ⟨B,fun x _ => (Complex.abs_im_le_norm _).trans (hB x)⟩ hg⟩

namespace RapidField

lemma smooth (h : RapidField v) : ContDiff ℝ ∞ v := by
  rw [← join_eq v]
  exact join_reg h.1.smooth h.2.smooth
lemma diff (h : RapidField v) : Differentiable ℝ v := h.smooth.differentiable (by simp)
lemma zero : RapidField 0 := by
  change RapidField (realField 0)
  rw [RapidField,real_re,real_im]
  exact ⟨.zero _,.zero _⟩
lemma add (h : RapidField u) (g : RapidField v) : RapidField (u+v) := by
  rw [RapidField,re_add,im_add]
  exact ⟨h.1.add g.1,h.2.add g.2⟩
lemma smul (h : RapidField u) (z : ℂ) : RapidField (z • u) := by
  rw [RapidField,re_smul,im_smul]
  exact ⟨(h.1.smul _).add (h.2.smul _),(h.1.smul _).add (h.2.smul _)⟩
lemma sum {ι : Type*} {v : ι → CField} (s : Finset ι) (h : ∀ i ∈ s, RapidField (v i)) :
    RapidField (∑ i ∈ s, v i) ∧ cjet (∑ i ∈ s, v i) = ∑ i ∈ s, cjet (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty,cjet_zero]; exact ⟨zero,rfl⟩
  | @insert i s hi ih =>
    have hi' := h i (by simp)
    obtain ⟨hs,he⟩ := ih (fun j hj => h j (by simp [hj]))
    rw [Finset.sum_insert hi,Finset.sum_insert hi,cjet_add hi'.diff hs.diff,he]
    exact ⟨hi'.add hs,rfl⟩

end RapidField
end Tangential.Twist
