module
public import Proofs.Radial.Maximum

/-! Complete monotonicity for every bounded positive cell. No symmetry
or periodicity in the tangential variable is required. -/
public noncomputable section
namespace Tangential
open Set
open scoped ContDiff
variable {V : Line} {W f g : Field} {n : ℕ} {x : Pt}

lemma Axial.prod_right_nonpos (h : Axial f) (k : Axial g)
    (hf : ∀ i < n, 0 ≤ radial^[i] f x)
    (hg : ∀ i, 1 ≤ i → i ≤ n → radial^[i] g x ≤ 0) :
    radial^[n] (f*g) x ≤ radial^[n] f x * g x := by
  have hh := h.prod_left k.neg hf (fun i hi hj => by
    rw [k.iter_neg,Pi.neg_apply]; exact neg_nonneg.mpr (hg i hi hj))
  simpa only [mul_neg,(h.mul k).iter_neg,Pi.neg_apply,neg_le_neg_iff] using hh

namespace Radial

lemma rapid_iter (ha : Axial f)
    (hh : ∀ n, Rates.Higher Rates.Rapid n (fun _ : Unit => f))
    (n : ℕ) (b : ℝ) (hb : 0 < b) : Control (-b) (radial^[n] f) :=
  bound_iter ha n (fun i => Control.of_bound (((hh (0+i)).iter_dx (m := i)).base.2 b hb))

variable (hw : PositiveCell V W) (hV : IsUpper V)
include hw hV

lemma deficit_ineq (hn : 0 < n) (hx : 0 ≤ x.1)
    (hi : ∀ i < n, 0 ≤ radial^[i] W x) :
    radial^[n] (lap W) x ≤ 2*(V x.1-W x)*radial^[n] W x := by
  have ha := hw.axial hV
  have he : lap W = (2 : ℝ) • (W * liftLine V) - W*W := by
    ext y
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,liftLine]
    linarith [hw.1.2 y]
  rw [he,((ha.mul hV.axial).smul _).iter_sub (ha.mul ha),
    (ha.mul hV.axial).iter_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  have hp := ha.prod_right_nonpos hV.axial hi (fun i hh _ => potential_sign hV i hh x hx)
  have hq := ha.prod_both ha hn (x := x) (fun i _ => hi i) (fun i _ => hi i)
  rw [show V x.1 = liftLine V x from rfl]
  linarith only [hp,hq]

theorem deficit (n : ℕ) : ∀ x ∈ right 0, 0 ≤ radial^[n] W x := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n.eq_zero_or_pos with rfl|hn
    · exact fun x _ => (hw.2.2 x).le
    intro x hx
    refine max_iter hw hV hn isClosed_univ (hw.axial hV)
      (rapid_iter (hw.axial hV) (hw.higher hV) _) ?_ ?_ x hx trivial
    · simp
    exact fun y hy _ => deficit_ineq hw hV hn hy.le (fun i hi => ih i hi y hy.le)

lemma coeff (n : ℕ) (hn : 1 ≤ n) (hx : 0 ≤ x.1) :
    radial^[n] (liftLine V - W) x ≤ 0 := by
  rw [hV.axial.iter_sub (hw.axial hV),Pi.sub_apply]
  exact sub_nonpos.mpr ((potential_sign hV n hn x hx).trans (deficit hw hV n x hx))

end Radial

theorem PositiveCell.complete (hw : PositiveCell V W) (hV : IsUpper V) (z : ℝ) :
    CompletelyMonotone (fun s => W (s,z)) := by
  intro n s hs
  exact (Radial.deficit hw hV n (s,z) hs).trans_eq (congrFun (radial_section W n z) s)

end Tangential

