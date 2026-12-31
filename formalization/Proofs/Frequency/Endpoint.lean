module
public import Proofs.Frequency.Domination

/-! The endpoint value of the action is the actual kinetic
integral of the pulse on the full plane. -/
public noncomputable section
namespace Tangential
open Filter Set MeasureTheory
open scoped Topology
variable {c : Cells} {F : ℝ → Field} {P : Line}

namespace Cells.Lines
variable (hc : c.Lines) (hq : c.PulseStatement)
include hc hq

lemma Mz_pos : 0 < c.Mz := by
  have h := ((hq.2.1 _).mpr rfl).1
  have hh := (h.1.localized hc.isUpper (t:=none) (h.decays hc.isUpper) 1).second
  rw [Mz,sqMass,Measure.restrict_univ]
  exact integral_pos_of_integrable_nonneg_ne_zero (hh.smooth.continuous.pow 2)
    (integrableOn_univ.mp hh.loc.sq) (fun _ => sq_nonneg _)
    (x:=(0,1)) (pow_ne_zero 2 (hq.2.2.2.1 _ _ one_pos).ne)

lemma jMax_pos : 0 < c.jMax := div_pos (hc.Mz_pos hq) tau_pos

theorem kinetic_limit {α : Type*} {l : Filter α} [l.IsCountablyGenerated]
    {G : α → Field} {T : α → ℝ} (hG : ∀ᶠ i in l, Wave c.upper (G i) (T i))
    (ht : Tendsto T l atTop) :
    Tendsto (fun i => sqMass (slab (T i)) (dy (G i))) l (𝓝 c.Mz) := by
  obtain ⟨A,hA,ha⟩ := hc.isUpper.uniform_slope
  obtain ⟨C,b,hC,hb,hh⟩ := hc.end_estimate hq
  let S (i : α) := belt (-(T i/2)) (-(T i/2)+T i)
  let f (i : α) := (S i).indicator (fun p => dy (G i) p ^ 2)
  have he : (fun i => ∫ p, f i p) =ᶠ[l] (fun i => sqMass (slab (T i)) (dy (G i))) := by
    filter_upwards [hG] with i hw
    have hk := (hw.1.core hc.isUpper hw.2.2.1).second
    have hp : Period (fun p => dy (G i) p ^ 2) (T i) := by
      simp only [sq]
      exact hk.period.mul hk.period
    unfold f
    rw [integral_indicator (show MeasurableSet (S i) from belt_meas ..)]
    exact (hp.from_slab hw.2.1 hk.localized.sq _).2
  have hi : Integrable (fun p : Pt =>
      (A*Real.exp (-1*|p.1|))*(C*Real.exp (-b*|p.2|))) :=
    ((exp_abs_int one_pos).const_mul A).mul_prod ((exp_abs_int hb).const_mul C)
  rw [Mz,sqMass,Measure.restrict_univ]
  refine Tendsto.congr' he (tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hi ?_)
  · filter_upwards [hG] with i hw
    exact ((diff_dy hw.1.1.1).continuous.pow 2).aestronglyMeasurable.indicator (belt_meas ..)
  · filter_upwards [hG,ht.eventually hh] with i hw hk
    filter_upwards with p
    by_cases hp : p ∈ S i
    · have hp' : |p.2| ≤ T i/2 := abs_le.mpr ⟨hp.1.le,by linarith only [hp.2]⟩
      unfold f
      rw [indicator_of_mem hp,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact (ha _ hw.1 hw.2.2.2.1 p).trans (mul_le_mul_of_nonneg_left
        ((le_abs_self _).trans (hk _ (.inl hw) p hp')) (by positivity))
    unfold f
    rw [indicator_of_notMem hp,norm_zero]
    positivity
  filter_upwards with p
  have hk : Tendsto (fun i => dy (G i) p) l (𝓝 (dy c.Q p)) := hc.long_jet hq hG ht 1 p
  refine (hk.pow 2).congr' ?_
  filter_upwards [ht.eventually (eventually_gt_atTop (2*|p.2|))] with i hi
  have hp : p ∈ S i := ⟨by linarith [neg_le_abs p.2],by linarith [le_abs_self p.2]⟩
  unfold f
  rw [indicator_of_mem hp]

end Cells.Lines

theorem ValleyPath.action_max (h : ValleyPath c F P) (hq : c.PulseStatement) :
    Tendsto (c.actionH F P) (𝓝[>] 0) (𝓝 c.jMax) := by
  have hi : ∀ᶠ H in 𝓝[>] (0:ℝ), H ∈ Ioo 0 c.HStar := Ioo_mem_nhdsGT h.lines.hStar_pos
  have he := h.lines.kinetic_limit hq (hi.mono fun _ hx => (h.waveH hx).1) h.length_zero
  exact (he.div_const tau).congr' (hi.mono fun _ hx => h.actionH_eq hx)

end Tangential
