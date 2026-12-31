module
public import Proofs.SelectAverage.Slope

/-! Bounded differentiation and dominated convergence for moving averages over a fixed fast-time window. -/
@[expose] public noncomputable section
namespace Tangential.SelectAverage
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild Tangential.Geometry CapField SelectStress SectionSample SelectCell

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {T K ε : ℝ} {u v f W : Field} {i j : ℕ} {C B β R : ℝ}
    {L Y Z₁ : Steps} {U D : Solutions} {φ : ℕ → ℕ} {H S : Line} {X : ℕ → Pt}

def mean (T h : ℝ) (f : Line) : Line :=
  fun y => (∫ t in (0:ℝ)..T, f (y+h*t))/T

lemma mean_deriv {f l : Line} (hd : ∀ y, HasDerivAt f (l y) y)
    (hl : Continuous l) (hk : ∀ y, |l y| ≤ K) (h T y : ℝ) :
    HasDerivAt (mean T h f) (mean T h l y) y := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun y => (hd y).continuousAt
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=volume)
    (F:=fun y t => f (y+h*t)) (F':=fun y t => l (y+h*t)) (a:=0) (b:=T)
    (x₀:=y) (bound:=fun _ => K) univ_mem ?_ ?_ ?_ ?_ intervalIntegrable_const ?_).2.div_const T
  · exact Eventually.of_forall fun y => (hc.comp (continuous_const.add
      (continuous_const.mul continuous_id))).aestronglyMeasurable
  · exact (hc.comp (continuous_const.add (continuous_const.mul continuous_id))).intervalIntegrable _ _
  · exact (hl.comp (continuous_const.add (continuous_const.mul continuous_id))).aestronglyMeasurable
  · exact Eventually.of_forall fun _ _ _ _ => by rw [Real.norm_eq_abs]; exact hk _
  exact Eventually.of_forall fun t _ z _ => by
    simpa only [mul_one] using! (hd (z+h*t)).comp z ((hasDerivAt_id' z).add_const (h*t))

lemma mean_limit {F : ℕ → Line} {l : Line}
    (hm : ∀ᶠ n in atTop, Continuous (F n) ∧ ∀ y, |F n y| ≤ K)
    (hl : ∀ t, Tendsto (fun n => F n (Y n+L n*t)) atTop (𝓝 (l t))) (T : ℝ) :
    Tendsto (fun n => mean T (L n) (F n) (Y n)) atTop (𝓝 ((∫ t in (0:ℝ)..T, l t)/T)) := by
  refine (intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => K)
    ?_ ?_ intervalIntegrable_const (Eventually.of_forall fun t _ => hl t)).div_const _
  · filter_upwards [hm] with n hn
    exact (hn.1.comp (continuous_const.add (continuous_const.mul continuous_id))).aestronglyMeasurable
  filter_upwards [hm] with n hn
  exact Eventually.of_forall fun t _ => by rw [Real.norm_eq_abs]; exact hn.2 _

def stressSeq (d : Built g c A I₀) (β : ℝ) (L : Steps) (U : Solutions) (n : ℕ) :=
  read d β (L n) (data A L U n)
def slopeSeq (d : Built g c A I₀) (β : ℝ) (L : Steps) (U : Solutions) (n : ℕ) :=
  SelectStress.rate d β (L n) (data A L U n)

lemma regular (d : Built g c A I₀) (hl : g.Localization c A) (hb : 0 < B)
    (hs : g.SequenceBound A B L U) (β : ℝ) :
    ∃ C K : ℝ, ∀ᶠ n in atTop, (Continuous (stressSeq d β L U n) ∧ ∀ y, |stressSeq d β L U n y| ≤ C) ∧
      (Continuous (slopeSeq d β L U n) ∧ ∀ y, |slopeSeq d β L U n y| ≤ K) ∧
      ∀ y, HasDerivAt (stressSeq d β L U n) (slopeSeq d β L U n y) y := by
  obtain ⟨C,K,_,_,hk⟩ := bounds d hl hb β
  refine ⟨C,K,?_⟩
  filter_upwards [hs.1.eventually hk,hs.1.eventually d.valid,hs.1.eventually (upper_sol d),
    bound_data hs] with n he hh ha hf
  have hd := fun y => applies hh ha hf β y
  refine ⟨⟨continuous_iff_continuousAt.mpr fun t => (hd t).2.2.continuousAt,(he _ hf).1⟩,
    ⟨?_,(he _ hf).2.1⟩,fun y => (hd y).2.2⟩
  have hc : Continuous (sumLine (change d β (L n) (data A L U n))) :=
    continuous_iff_continuousAt.mpr fun t => ((hd 0).2.1.derivative t).continuousAt
  exact hc.comp (continuous_id.div_const _)

end Tangential.SelectAverage
