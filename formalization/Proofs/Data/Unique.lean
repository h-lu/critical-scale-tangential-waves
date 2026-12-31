module
public import Proofs.Data.Reverse

/-! Determination by two scalar data. All constants controlling growth
are selected before either of the two normalized fields. -/
@[expose] public noncomputable section
namespace Tangential
open Set Filter MeasureTheory Rates Data
open scoped ContDiff
variable {ν : ℝ} {D w u : Field} {c : Cells}

lemma Rates.Rapid.tilt {F : Unit → Field} (h : Rapid F) (hn : 0 ≤ ν) : Tilted ν F := by
  intro b hb
  obtain ⟨C,hC,hh⟩ := h b hb
  refine ⟨C,hC,fun i x => (hh i x).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (le_add_of_nonneg_right
    (mul_nonneg hn (abs_nonneg _)))) hC.le

lemma Cells.NormalizedDeficit.reg (hw : c.NormalizedDeficit w) (hc : c.Lines) (hn : 0 ≤ ν) :
    Reg ν 1 w := Higher.map (fun _ h => h.tilt hn) (hw.higher hc 1)

namespace Data

def multiplier := Real.sqrt ((6/5)/tau)*Real.sqrt (2*Rank.B)
lemma multiplier_pos : 0 < multiplier := by
  have := Rank.B_pos
  unfold multiplier tau
  positivity

lemma average_eq (w : Field) (z : ℝ) : average w z = multiplier*observe w z := by
  unfold average observe dot row multiplier
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  simp only [eGauss,Rank.E_norm]
  rw [Rank.E_eq]
  have hB := Rank.B_pos
  have : 0 < Real.sqrt (2*Rank.B) := by positivity
  field_simp

lemma average_deriv (h : Reg ν 1 w) (z : ℝ) :
    HasDerivAt (average w) (multiplier*observe (dy w) z) z := by
  rw [show average w = fun t => multiplier*observe w t from funext (average_eq w)]
  exact (observe_deriv h z).const_mul _

lemma equal_data (h : Reg ν 1 w) (k : Reg ν 1 u) {z : ℝ}
    (h1 : average w z = average u z) (h2 : deriv (average w) z = deriv (average u) z) :
    sectionData (w-u) z = 0 := by
  rw [average_eq,average_eq] at h1
  rw [(average_deriv h _).deriv,(average_deriv k _).deriv] at h2
  rw [observe_sub h k,sub_eq_zero,data_eq,data_eq,
    mul_left_cancel₀ multiplier_pos.ne' h1,mul_left_cancel₀ multiplier_pos.ne' h2]

lemma small_rate (hc : c.Lines) :
    ∃ ν : ℝ, 0 < ν ∧ 2*ν < 1/20 ∧
    ∀ w u D, c.NormalizedDeficit w → c.NormalizedDeficit u → c.DifferenceField w u ν D → Even D := by
  obtain ⟨a,ha,hg⟩ := hc.isUpper.trace_gap
  have gap : GapAt a := fun U hu => hg none U trivial hu
  let d := Real.sqrt (a/2)
  have hd : 0 < d := by unfold d; positivity
  have hda : d^2 < a := by unfold d; rw [Real.sq_sqrt (by positivity)]; linarith
  have hr := Real.sqrt_pos.mpr hc.v₀_pos
  let ν := min (1/80) (d/Real.sqrt c.v₀/2)
  have hn : 0 < ν := lt_min (by norm_num) (by positivity)
  have h1 : 2*ν < 1/20 := by linarith [show ν ≤ 1/80 from min_le_left _ _]
  have h2 : ν*Real.sqrt c.v₀ < d := by
    rw [← lt_div_iff₀ hr]
    exact lt_of_le_of_lt (min_le_right ..) (half_lt_self (by positivity))
  exact ⟨ν,hn,h1,fun _ _ _ hw hu hD => hD.even hc hw hu gap hd hda hn.le h2⟩
end Data

theorem Cells.Lines.two_data (hc : c.Lines) (hr : c.RankBounds) : c.TwoData := by
  obtain ⟨ν,hn,ht,hν⟩ := small_rate hc
  refine ⟨ν,hn,fun w u hw hu z => ?_⟩
  have bg : Background c w u := ⟨hc,hr,hw,hu⟩
  have he : ∀ D, c.DifferenceField w u ν D → sectionData D z = 0 → D = 0 :=
    fun _ hD => bg.rigidity hD hn.le ht (hν w u _ hw hu hD)
  constructor
  · intro D F hD hF hz
    apply sub_eq_zero.mp
    apply he _ (hD.sub hF)
    rw [observe_sub (hD.higher hc hw hu hn.le 1) (hF.higher hc hw hu hn.le 1),hz,sub_self]
  · intro h1 h2
    exact sub_eq_zero.mp (he _ (hw.subtract hu hn.le)
      (equal_data (hw.reg hc hn.le) (hu.reg hc hn.le) h1 h2))

end Tangential
