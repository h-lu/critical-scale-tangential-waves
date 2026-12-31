module
public import Proofs.ModeIntegral.Slice

/-! Passage to normal integrals at moving tangential locations, with a uniform exponential majorant. -/
@[expose] public noncomputable section
namespace Tangential.ModeIntegral
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure ModeBounds ModeChart ModeWindow ModeCompact ModeScale
open Wall.Blowup Deformation

variable {g : Geometry} {h a ρ t s y S η : ℝ} {p x : Pt} {f r R V : Field}
  {H Y Z T : Steps} {U W F G : Solutions} {X : ℕ → Pt} {cell : Cells}
variable {u v : Field} {B M D L : ℝ} {b : ModePeak.Bounds L}

structure Test (ρ : ℝ) (H : Steps) (F : Solutions) (f : Field) : Prop where
  smooth : ∀ n, ContDiff ℝ ∞ (F n)
  cut : ∀ n, Cut ρ (H n) (F n)
  fall : Fall F
  limit : Follows F f
  cont : Continuous f

structure Background (ρ : ℝ) (H : Steps) (U : Solutions) (u : Field) : Prop where
  smooth : ∀ n, ContDiff ℝ ∞ (U n)
  bound : ∀ A : ℝ, ∃ M > 0, ∀ᶠ n in atTop, ∀ p : Pt, ρ⁻¹*p.1 ∈ ReflectLift.band (H n) →
    |p.2| ≤ A → |U n p| ≤ M
  limit : Follows U u
  cont : Continuous u

lemma Test.bg (e : Test ρ H F f) : Background ρ H F f := by
  refine ⟨e.smooth,fun _ => ?_,e.limit,e.cont⟩
  obtain ⟨a,M,ha,hM,he⟩ := e.fall
  refine ⟨M,hM,?_⟩
  filter_upwards [he] with n hn p _ _
  exact (hn p).trans (mul_le_of_le_one_right hM.le
    (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (abs_nonneg _))))

lemma Test.limit_bound (e : Test ρ H F f) :
    ∃ a M : ℝ, 0 < a ∧ 0 < M ∧ ∀ p, |f p| ≤ M*exp (-a*|p.1|) := by
  obtain ⟨a,M,ha,hM,he⟩ := e.fall
  exact ⟨a,M,ha,hM,fun p => le_of_tendsto (e.limit.point p).abs (he.mono fun _ h => h p)⟩

lemma Test.read (e : Test ρ H F f) (b : Background ρ H U u)
    (ht : Tendsto T atTop (𝓝 t)) :
    Tendsto (fun n => proj (F n) (U n) (T n)) atTop (𝓝 (proj f u t)) := by
  obtain ⟨a,M,ha,hM,he⟩ := e.fall
  obtain ⟨C,hC,hb⟩ := b.bound (|t|+1)
  refine tendsto_integral_filter_of_dominated_convergence
    (fun s : ℝ => (C*M)*exp (-a*|s|)) (Eventually.of_forall fun n =>
      (((b.smooth n).continuous.comp (continuous_id.prodMk continuous_const)).mul
      ((e.smooth n).continuous.comp (continuous_id.prodMk continuous_const))).aestronglyMeasurable)
    ?_ ((exp_abs_int ha).const_mul _) (Eventually.of_forall fun s =>
      (b.limit (s,t) _ (tendsto_const_nhds.prodMk_nhds ht)).mul
        (e.limit (s,t) _ (tendsto_const_nhds.prodMk_nhds ht)))
  filter_upwards [he,hb,ht.abs.eventually (ge_mem_nhds (lt_add_one _))] with n hn hm hk
  filter_upwards with s
  rw [Real.norm_eq_abs,abs_mul,mul_assoc]
  by_cases hs : ρ⁻¹*s ∈ ReflectLift.band (H n)
  · exact mul_le_mul (hm (s,T n) hs hk) (hn (s,T n)) (abs_nonneg _) hC.le
  rw [e.cut n (s,T n) hs,abs_zero,mul_zero]
  positivity

lemma Cut.int (hc : Cut ρ h r) (hρ : 0 < ρ) (hr : Continuous r) (t : ℝ) :
    Integrable (fun s => r (s,t)) := by
  let M := ρ*(2/√h)
  rw [← integrableOn_iff_integrable_of_support_subset (s:=Icc (-M) M)
    (f:=fun s => r (s,t)) (by
    intro s hs
    by_contra hp
    apply hs
    apply hc
    intro he
    apply hp
    rw [mem_Icc,← abs_le,show M = ρ*(2/√h) from rfl,← inv_mul_le_iff₀ hρ,
      ← abs_of_pos (inv_pos.mpr hρ),← abs_mul]
    exact abs_le.mpr he)]
  exact (hr.comp (continuous_id.prodMk continuous_const)).continuousOn.integrableOn_compact isCompact_Icc

end Tangential.ModeIntegral
