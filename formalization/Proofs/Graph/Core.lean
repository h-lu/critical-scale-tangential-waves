module
public import Proofs.Nodal.Wave
public import Proofs.Stress.Sign
public import Waves.Bifurcation

/-! A common operator core for the two line states and for all angular
speeds. The conditions are on the actual lifted fields. -/
@[expose] public noncomputable section
namespace Tangential
open Set Rates MeasureTheory Galerkin
open scoped ContDiff
variable {T : ℝ} {f g : Field} {c : Cells} {V : Line}

structure Core (T : ℝ) (f : Field) : Prop where
  period : Period f T
  high : ∀ n, Higher Rapid n (fun _ : Unit => f)

lemma PositiveCell.core (h : PositiveCell V f) (hV : IsUpper V) (hp : Period f T) :
    Core T f := ⟨hp,h.higher hV⟩

namespace Core
lemma zero (T : ℝ) : Core T 0 := by
  refine ⟨rfl,fun n => ?_⟩
  induction n with
  | zero =>
    exact ⟨fun _ => contDiff_const,fun b _ => ⟨1,one_pos,fun _ x => by simp; positivity⟩⟩
  | succ n ih =>
    rw [Higher]
    simp only [dx_zero,dy_zero]
    exact ⟨ih,ih,ih⟩

variable (hf : Core T f)
include hf
lemma smooth : ContDiff ℝ ∞ f := (hf.high 0).base.1 ()
lemma diff : Differentiable ℝ f := hf.smooth.differentiable (by simp)
lemma decay : NormalDecay f := NormalDecay.of_higher (hf.high 0)
lemma localized : Localized (some T) f := hf.decay.on_slab _
lemma l2 : L2Cell (some T) f := hf.localized.l2
lemma first : Core T (dx f) := ⟨hf.period.dx,fun n => (hf.high (n+1)).2.1⟩
lemma second : Core T (dy f) := ⟨hf.period.dy hf.diff,fun n => (hf.high (n+1)).2.2⟩
lemma add (hg : Core T g) : Core T (f+g) :=
  ⟨congrArg₂ (·+·) hf.period hg.period,fun n => Higher.add Rapid.add (hf.high n) (hg.high n)⟩
lemma sub (hg : Core T g) : Core T (f-g) :=
  ⟨congrArg₂ (·-·) hf.period hg.period,fun n => Higher.sub Rapid.sub (hf.high n) (hg.high n)⟩
lemma smul (a : ℝ) : Core T (a • f) :=
  ⟨congrArg (a • ·) hf.period,fun n => Higher.mul Rapid.add Growth.mul_rapid
    (higher_const Unit a n) (hf.high n)⟩
lemma mul (hg : Core T g) : Core T (f*g) :=
  ⟨hf.period.mul hg.period,fun n => Higher.mul Rapid.add Growth.mul_rapid
    (Higher.map (fun _ h => h.growth) (hf.high n)) (hg.high n)⟩
lemma weighted (hV : IsUpper V) : Core T (liftLine V*f) :=
  ⟨Period.mul rfl hf.period,fun n => Higher.mul Rapid.add Growth.mul_rapid
    (Rates.upper Unit hV n) (hf.high n)⟩
lemma position : Core T ((Prod.fst : Field)*f) :=
  ⟨Period.mul rfl hf.period,fun n => Higher.mul Rapid.add Growth.mul_rapid
    (higher_x Unit n) (hf.high n)⟩
lemma angular : Core T (K f) := by simpa [K] using hf.second.second.smul (-1)
lemma operator (hV : IsUpper V) : Core T (A V f) := by
  simpa only [A,lap,neg_one_smul,Pi.add_def] using
    ((hf.first.first.add hf.second.second).smul (-1)).add ((hf.weighted hV).smul 2)

lemma form (ht : 0 < T) : CellForm (some T) (jet f) :=
  jet_form (hf.smooth.of_le (by simp)) ⟨ht,hf.period⟩
    (hf.localized.confined hf.first.localized hf.second.localized)
lemma strong (ht : 0 < T) (hV : IsUpper V) : Strong V T f :=
  ⟨c2 hf.smooth,hf.form ht,hf.first.first.l2,hf.second.second.l2,(hf.operator hV).l2⟩
lemma regular (ht : 0 < T) (hV : IsUpper V) : Regular V T f :=
  ⟨hf.smooth,hf.strong ht hV,hf.second.strong ht hV,(hf.operator hV).form ht⟩

end Core

def coreSpace (T : ℝ) : Submodule ℝ Field where
  carrier := {f | Core T f}
  add_mem' := fun hf hg => Core.add hf hg
  zero_mem' := Core.zero T
  smul_mem' := fun a _ h => Core.smul h a

lemma core_of_mode (hV : IsUpper V) {a : ℝ} (hp : Period f T)
    (hr : NormalDecay f) (hs : ContDiff ℝ ∞ f) (ha : A V f = a • f) : Core T f := by
  refine ⟨hp,fun n => ?_⟩
  induction n with
  | zero => exact ⟨fun _ => hs,hr.2⟩
  | succ n ih =>
    apply Higher.next Rapid.gradient ih
    have he : (fun _ : Unit => lap f) =
        ((fun (_ : Unit) (_ : Pt) => (2:ℝ)) * (fun (_ : Unit) => liftLine V) -
          (fun (_ : Unit) (_ : Pt) => a)) * (fun (_ : Unit) => f) := by
      funext i x
      have h := congrFun ha x
      simp only [A,Pi.mul_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.add_apply,Pi.neg_apply] at h ⊢
      linarith only [h]
    rw [he]
    exact Higher.mul Rapid.add Growth.mul_rapid
      (Higher.sub Growth.sub (Higher.mul Growth.add Growth.mul (higher_const _ _ _) (upper Unit hV n))
        (higher_const _ _ _)) ih

lemma Galerkin.Frame.core (b : Frame c T) (i : Index) : Core T (b.vec i) := by
  apply core_of_mode b.lines.isUpper (b.strong i).allowed.2 _ (b.regular i).smooth (b.op i)
  obtain ⟨C,hC⟩ := periodic_bound b.pos (Angle.test b.pos i.2).1.continuous (Angle.test b.pos i.2).2
  have hq : NormalBound (transverse (Angle.q T i.2)) :=
    NormalBound.bounded ((Angle.test b.pos i.2).1.continuous.comp continuous_snd)
      (fun x => hC x.2)
  exact ((b.mode i.1).decay b.lines.isUpper.confines).mul hq

end Tangential

