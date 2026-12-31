module
public import Proofs.TrialBound.ChartError

/-! The entire small chart and the full physical trial bounds of Lemma 6.2. -/
@[expose] public noncomputable section
namespace Tangential.Certificate.TrialBound
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Chart
variable {V : Line} {t : ℝ}

lemma errors (hv : IsUpper V) (s : Bool) (ht : t ∈ seg) :
    MemLp (err V s t) 2 μstrip ∧ MemLp (Trials.trialPrime (err V s) t) 2 μstrip ∧
    Trials.N (err V s t) < 1/10^6 ∧ Trials.N (Trials.trialPrime (err V s) t) < 1/10^4 := by
  let a := fun u => valid.approx s u + chart.changeV hv s u
  have ha : ‖a t‖ ≤ 3/10^6 :=
    (norm_add_le ..).trans ((add_le_add (valid.approx_le s ht)
      (Chart.Data.change_le (verified s) hv ht)).trans (by norm_num))
  have hl (u : ℝ) (hu : u ∈ seg) : ‖a u - a t‖ ≤ 1/10^4*|u-t| := by
    unfold a
    rw [add_sub_add_comm]
    exact (norm_add_le ..).trans ((add_le_add (valid.approx_lip s hu ht)
      (Chart.Data.change_lip (verified s) hv hu ht)).trans (by linarith only [abs_nonneg (u-t)]))
  have hh := Profile.speed (err_profile hv s) ht (by norm_num : (0:ℝ) ≤ 1/10^4)
    (fun p => err_diff V s p t) hl
  exact ⟨(err_profile hv s t).strip_mem,hh.1,
    (err_profile hv s t).norm_le.trans_lt
      ((div_le_div_of_nonneg_right ha (by norm_num : (0:ℝ) ≤ 3.51)).trans_lt (by norm_num)),
    hh.2.trans_lt (by norm_num)⟩

theorem small_chart (hv : IsUpper V) :
    Trials.SmallChart V (curve false) (curve true) chart.freq := by
  have hn := TrialWeak.normal_levels hv (x:=curve false 0) X_start
  refine ⟨chart_poly false,chart_poly true,scalar,fun x y => ?_,frequency.1,frequency.2.1,
    frequency.2.2,X_mass,G_mass.1,G_mass.2,hn.1,hn.2,fun t ht => ?_⟩
  · rw [value,value,X_start]
    exact ⟨rfl,G_first _⟩
  have hs : t ∈ seg := by rw [seg,← show (0.2:ℝ) = 1/5 by norm_num]; exact ht
  have hx := uniform false hs
  have hy := uniform true hs
  norm_num [Chart.Data.boxSize] at hx hy
  refine ⟨trial hv (verifiedX.modes t),trial hv (verifiedY.modes t),half_x t,half_y t,
    (strict_range hs).1,(strict_range hs).2,strict_slope hs,uniform_move hs,?_,?_,
    angular_x hs,angular_y hs,uniform_speed false hs,uniform_speed true hs,
    angular_speed false hs,angular_speed true hs,?_⟩
  · rw [value]
    linarith only [hx]
  · rw [value]
    linarith only [hy]
  rw [err_x,err_y]
  rintro R (rfl | h)
  · exact errors hv false hs
  obtain rfl := Set.mem_singleton_iff.mp h
  exact errors hv true hs

theorem bounds (hv : IsUpper V) : Trials.Bounds V :=
  ⟨curve false,curve true,chart.freq,U,small_chart hv,middle_trials hv⟩

end Tangential.Certificate.TrialBound
