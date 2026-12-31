module
public import Proofs.TrialWeak.Tests
public import Proofs.Spectral.NormalGap

/-! Strict bounds for the first two normal levels from the saved normal matrices. -/
@[expose] public noncomputable section
namespace Tangential.TrialWeak
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Rect Spectral Certificate
variable {V : Line} {X : Field} {B : ℝ}

lemma growth (hv : IsUpper V) (hx : Continuous X) (hb : Uniform univ X B) :
    Growth (liftLine V - X) := by
  obtain ⟨A,hA⟩ := hv.matched.2.2
  refine ⟨(hv.continuous.comp continuous_fst).sub hx,A+B,?_⟩
  intro p
  have hu := (abs_le.mp (hA p.1)).2
  have hh := hv.above p.1
  rw [Pi.sub_apply,liftLine]
  exact (abs_sub ..).trans (by rw [abs_of_pos (hv.pos _)]; linarith only [hu,hb p trivial])

lemma exterior (hv : IsUpper V) (hb : Uniform univ X B) {d : ℝ} (hd : d+2*B ≤ 18)
    (p : Pt) (_ : p ∈ Trials.strip) (hp : 9 ≤ p.1) :
    d ≤ 2*(liftLine V-X) p := by
  rw [Pi.sub_apply,liftLine]
  linarith only [hd,hp,(le_abs_self _).trans (hv.above p.1).le,(abs_le.mp (hb p trivial)).2]

lemma normal_cert {z d : ℝ} {a : Vec} (hv : IsUpper V)
    (hs : Check (Finset.range 13) index 5 z (profile (center ng nl)) a)
    (hd : d+1/10^6 ≤ z) (hu : d ≤ 4) :
    Certified 5 d (liftLine (V-X₀)) (Finset.range 13) index a := by
  have h : liftLine (V-X₀) = liftLine V - liftLine X₀ := rfl
  rw [h]
  have hc := (normal_dom hv base_pos).smooth.continuous
  refine ⟨growth hv hc normal_bound,exterior hv normal_bound (by linarith only [hu]),
    5,z,_,hs,le_rfl,?_⟩
  intro p hp
  have hn : |9*p.1| ≤ 9 := by
    rw [abs_of_nonneg (mul_nonneg (by norm_num) hp.1.1)]
    exact mul_le_of_le_one_right (by norm_num) hp.1.2
  rw [profile,scaled_val,Pi.sub_apply,← normal_phys 1,physical_apply]
  simp only [ite_eq_left hn,mul_div_cancel_left₀ _ (by norm_num : (9:ℝ) ≠ 0),one_mul,liftLine]
  linarith only [hd,(abs_le.mp (Upper.approx hv hp.1)).2]

theorem normal_levels (hv : IsUpper V) {x : GraphJet} (hx : Trials.value x = liftLine X₀) :
    -2.8 < Trials.normalLevel V x 1 ∧ 3.4 < Trials.normalLevel V x 2 := by
  let W := V-X₀
  have hw : Continuous W := (confines hv).1
  have hn := line_tests (V:=fun s => 2*W s) (continuous_const.mul hw)
  have he : Trials.normalLevel V x =
      level (LineDomain ray) (lineMass ray) (lineQ ray (fun s => 2*W s)) := by
    rw [Trials.normalLevel,hx]
    simp only [W,liftLine,Pi.sub_apply,mul_sub]
  rw [he]
  constructor
  · have hc := normal_cert (d:=-28/10+1/10^6) hv lower_test (by norm_num) (by norm_num)
    refine lt_of_lt_of_le (by norm_num : (-2.8:ℝ) < -28/10+1/10^6) (first hn ?_)
    exact fun u hu => hc.line_bound hu (lower_zero _)
  have hc := normal_cert (d:=34/10+1/10^6) hv upper_test (by norm_num) (by norm_num)
  obtain ⟨l,hl⟩ := functional (Finset.range 13) index w25.correct
  refine lt_of_lt_of_le (by norm_num : (3.4:ℝ) < 34/10+1/10^6)
    (second hn ((l.comp valueMap).comp lift) ?_)
  exact fun u hu he => hc.line_bound hu ((hl _ (lift_confined hu).1.1).symm.trans he)

end Tangential.TrialWeak
