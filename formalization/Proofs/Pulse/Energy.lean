module
public import Proofs.Pulse.Joint

/-! Energy and vanishing are equivalent for positive cells. We keep
the resulting form-domain statement for every derivative. -/
@[expose] public noncomputable section
namespace Tangential
open MeasureTheory Set
open scoped ContDiff
variable {f g : Field} {V : Line} {t : Option ℝ} {T : ℝ} {n : ℕ}

def FiniteEnds (t : Option ℝ) (f : Field) : Prop :=
  match t with
  | none => Decays f
  | some L => 0 < L

lemma NormalDecay.on_slab (h : NormalDecay f) (T : ℝ) : Localized (some T) f := by
  refine ⟨h.bound,fun b hb => ?_⟩
  obtain ⟨C,_,hC⟩ := h.2 b hb
  exact ⟨fun _ => C,Angle.localL1 continuous_const,fun x => (hC () x).trans_eq (mul_comm _ _)⟩

def LocalDerivatives (t : Option ℝ) (n : ℕ) (f : Field) :=
  Rates.Higher (fun F => Localized t (F ())) n (fun _ : Unit => f)

lemma PositiveCell.localized (h : PositiveCell V f) (hV : IsUpper V) (he : FiniteEnds t f)
    (m : ℕ) : LocalDerivatives t m f := by
  cases t with
  | some T =>
    suffices aux : ∀ {g : Field} {k : ℕ},
        Rates.Higher Rates.Rapid k (fun _ : Unit => g) → LocalDerivatives (some T) k g from
      aux (h.higher hV m)
    intro g k hg
    induction k generalizing g with
    | zero => exact ⟨hg.base.1,(NormalDecay.of_higher hg).on_slab T⟩
    | succ _ ih => exact ⟨ih hg.1,ih hg.2.1,ih hg.2.2⟩
  | none =>
    suffices aux : ∀ {g : Field} {k : ℕ},
        Rates.Higher Rates.Joint k (fun _ : Unit => g) → LocalDerivatives none k g from
      aux (h.joint_higher hV he m)
    intro g k hg
    induction k generalizing g with
    | zero => exact ⟨hg.base.1,hg.base.2.localized () (hg.base.1 ()).continuous⟩
    | succ _ ih => exact ⟨ih hg.1,ih hg.2.1,ih hg.2.2⟩

namespace LocalDerivatives
variable (h : LocalDerivatives t n f)
include h
lemma smooth : ContDiff ℝ ∞ f := Rates.Higher.base h |>.1 ()
lemma loc : Localized t f := (Rates.Higher.base h).2
omit h in
lemma first (h : LocalDerivatives t (n+1) f) : LocalDerivatives t n (dx f) := h.2.1
omit h in
lemma second (h : LocalDerivatives t (n+1) f) : LocalDerivatives t n (dy f) := h.2.2
omit h in
lemma form (h : LocalDerivatives t (n+1) f) (ha : Allowed t f) : CellForm t (jet f) :=
  jet_form (h.smooth.of_le (by simp)) ha (h.loc.confined h.first.loc h.second.loc)

end LocalDerivatives

theorem PositiveCell.pulse (h : PositiveCell V f) (hV : IsUpper V) (hd : Decays f) :
    Pulse V f := by
  have h1 := h.localized hV (t := none) hd 1
  have hi := (h1.form trivial).int_density hV.matched.lift
  unfold density at hi
  exact ⟨h,by simpa [IntegrableOn,region,jet,liftLine] using hi⟩

theorem IsUpper.pulse_iff (hV : IsUpper V) (W : Field) :
    Pulse V W ↔ PositiveCell V W ∧ Decays W :=
  ⟨fun h => ⟨h.1,h.decays hV⟩,fun h => h.1.pulse hV h.2⟩

lemma Pulse.shift (h : Pulse V f) (a : ℝ) : Pulse V (Tangential.shift f a) := by
  refine ⟨h.1.shift a,?_⟩
  rw [dx_shift,dy_shift (h.1.1.1.differentiable (by decide))]
  exact ((move_preserving a).integrable_comp_emb (move_embedding a)).mpr h.2

lemma Pulse.aperiodic (h : Pulse V f) (hV : IsUpper V) (ht : 0 < T) : ¬ Period f T := by
  intro hp
  have he := hp.zero_of_l2 ht h.1.1.1.continuous (h.l2 hV)
  exact (h.1.2.2 0).ne' (congrFun he 0)

lemma Pulse.varies (h : Pulse V f) (hV : IsUpper V) : Varies f := by
  by_contra hn
  exact h.aperiodic hV one_pos (funext fun x => not_ne_iff.mp fun he =>
    hn ⟨x.1,x.2+1,x.2,he⟩)

end Tangential

