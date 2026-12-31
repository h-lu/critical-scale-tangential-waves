module
public import Proofs.Trace.Split

/-! Proposition 2.4 on the full weak form domain and the combined
support statement for Propositions 2.3 and 2.4. -/
public noncomputable section
namespace Tangential
open Set MeasureTheory Filter
open scoped Topology ContDiff

namespace Trace
variable {V : Line} {W : Field} {t : Option ℝ} {v : Jet}
variable {B C a d : ℝ}

lemma estimate (hw : PositiveCell V W) (hV : IsUpper V)
    (hB : ∀ x, W x ≤ B) (hC : ∀ x, |dx (dx W) x| ≤ C)
    (hd : 0 < d) (hs : ∀ s ∈ Icc 0 (B+V 0), d*s ≤ deriv V s)
    (ha : 0 < a) (ha' : a*(d+C) ≤ 2*V 0*d)
    (hp : Allowed t W) (hv : CellForm t v) (hz : ZeroNormalTrace v) :
    a*cellMass t v ≤ cellQ t (liftLine V-W) v := by
  have hu : Matched (liftLine V-W) :=
    (hV.matched.sub_iff W).mpr ⟨hw.1,hw.2.1⟩
  have hb (x : Pt) : -(2*B) ≤ 2*(liftLine V-W) x := by
    change _ ≤ 2*(V x.1-W x)
    linarith [hV.pos x.1,hB x]
  have hh (x : Pt) (hx : 0 < x.1) :
      a*comparison d W x ≤ -lap (comparison d W) x + 2*(liftLine V-W) x*comparison d W x := by
    calc
      _ ≤ a*((d+C)*x.1) := mul_le_mul_of_nonneg_left (upper hw hV hC hx) ha.le
      _ ≤ 2*V 0*d*x.1 := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right ha' hx.le
      _ ≤ _ := lower hw hV hd hB hs hx
  have hregular := regular hw hV hp d
  obtain ⟨h1,h2⟩ := split hv hz
  rw [mass_split h1 h2,q_split h1 h2 hu,mul_add]
  apply add_le_add
  · refine Ground.inequality h1 hu hregular ?_ hb (fun x hx =>
      hh x ((positive_iff hw hV hd x).mp hx))
    filter_upwards with x
    by_cases hx : 0 < x.1
    · exact Or.inr (pos hw hV hd hx)
    exact Or.inl (indicator_of_notMem (show x ∉ plus from hx) _)
  · refine Ground.inequality h2 hu hregular.neg ?_ hb ?_
    · filter_upwards [ne_axis t] with x hx
      rcases hx.lt_or_gt with h|h
      · exact Or.inr ((negative_iff hw hV hd x).mpr h)
      exact Or.inl (indicator_of_notMem (show x ∉ plusᶜ from not_not.mpr h) _)
    · intro x hx
      have h := hh (-x.1,x.2) (neg_pos.mpr ((negative_iff hw hV hd x).mp hx))
      rw [flip hw hV,Pi.neg_apply,← show comparison d W (-x.1,x.2) =
        -comparison d W x from odd hw hV _ _ _]
      exact h

lemma uniform_second (hV : IsUpper V) (hb : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ W, PositiveCell V W → supAbs univ W ≤ B →
      ∀ x, |dx (dx W) x| ≤ C := by
  obtain ⟨C,hC,h⟩ := hV.uniform_mixed B 1 hb one_pos 2 0
  refine ⟨C,hC,fun W hw hB x => ?_⟩
  have hh := h W hw (fun y _ => (hw.2.1.le_sup y).trans hB) x
  rw [mixed_eq] at hh
  exact hh.trans (mul_le_of_le_one_right hC.le (Real.exp_le_one_iff.mpr (by simp)))

end Trace

theorem IsUpper.trace_gap {V : Line} (hV : IsUpper V) : Cells.TraceGap := by
  obtain ⟨B,hB,hb⟩ := hV.amplitude_cap
  obtain ⟨C,hC,hc⟩ := Trace.uniform_second hV hB
  have h0 := hV.pos 0
  obtain ⟨d,hd,hs⟩ := hV.lower_slope (add_pos hB h0)
  let a := min (2*V 0) (2*V 0*d/(d+C))
  have ha : 0 < a := by unfold a; positivity
  have ha' : a*(d+C) ≤ 2*V 0*d := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨a,ha,fun t U hp hu v hv hz => ?_⟩
  have hr : Matched (liftLine V-(liftLine V-U)) := by simpa
  rcases (hV.matched.reduction (fun s => (hV.pos s).le) _).mp hr with he|hw
  · rw [← sub_eq_zero.mp he,q_eq,cellMass,sqMass,← integral_const_mul]
    refine integral_mono (hv.int_mass.const_mul _) (hv.int_density hV.matched.lift) ?_
    intro x
    have h1 : a ≤ 2*V x.1 := (min_le_left _ _).trans
      (mul_le_mul_of_nonneg_left (hV.minimum _) (by norm_num))
    change a * v.1 x ^ 2 ≤ 1*(v.2.1 x ^ 2+v.2.2 x ^ 2)+2*V x.1*v.1 x ^ 2
    exact (mul_le_mul_of_nonneg_right h1 (sq_nonneg _)).trans (le_add_of_nonneg_left (by positivity))
  · simpa using Trace.estimate hw hV (fun x => (hw.bound x).trans (hb _ hw))
      (hc _ hw (hb _ hw)) hd hs ha ha' (hp.sub_line V) hv hz

namespace Support

theorem uniform_cell_bounds : ∃ c : Cells,
    c.Lines ∧ c.Reduction ∧ c.AmplitudeBound ∧ Cells.TraceGap := by
  obtain ⟨c,hc,hR,hA⟩ := exists_cell_bounds
  exact ⟨c,hc,hR,hA,hc.isUpper.trace_gap⟩

end Support
end Tangential

