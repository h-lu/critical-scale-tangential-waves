module
public import Proofs.NeumannGap.Parts

/-! The energy of a signed component controlled by its boundary flux. -/
@[expose] public noncomputable section
namespace Tangential.NeumannGap
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open LineForm
open scoped RealInnerProductSpace

variable {f U : Line} {a b : ℝ}

def residual (U f : Line) (s : ℝ) := U s * f s - deriv (deriv f) s

lemma Regular.second_cont (h : Regular f) : Continuous (deriv (deriv f)) :=
  (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1+1) f from h.smooth)).2.2.continuous_deriv
    (by norm_num)

lemma flux_bound (h : Regular f) (ha : Boundary f a) (hab : a ≤ b)
    (hi : Integrable (cost U f)) (he : ∀ s ∈ Ioo a b, residual U f s * f s ≤ 0) :
    (∫ s in a..b, cost U f s) ≤ f b * deriv f b := by
  let F := fun s => deriv f s * deriv f s + f s * deriv (deriv f) s
  have hc : Continuous F := (h.d2.continuous.mul h.d2.continuous).add
    (h.diff.continuous.mul h.second_cont)
  have ht := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => f s * deriv f s)
    (fun s _ => (h.diff s).hasDerivAt.mul (h.d2 s).hasDerivAt) (hc.intervalIntegrable (μ:=volume) a b)
  have hz : f a * deriv f a = 0 := by
    rcases ha with ha|ha
    · rw [ha,zero_mul]
    rw [ha,h.d0,mul_zero]
  rw [hz,sub_zero] at ht
  rw [← ht,intervalIntegral.integral_of_le hab,intervalIntegral.integral_of_le hab,
    ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  apply setIntegral_mono_on hi.integrableOn (hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    measurableSet_Ioo
  intro x hx
  specialize he x hx
  unfold residual at he
  unfold cost F
  linarith only [he]

lemma finite_piece (h : Regular f) (ha : 0 ≤ a) (hab : a < b)
    (hz : Boundary f a) (hb : f b = 0) (hi : Integrable (cost U f))
    (hn : ∀ s ∈ Ioo a b, f s ≠ 0) (he : ∀ s ∈ Ioo a b, residual U f s * f s ≤ 0) :
    Piece U (trim f (Ioo a b)) := by
  apply trim_piece h isOpen_Ioo (Ioo_subset_Ioi_self.trans (Ioi_subset_Ioi ha))
    (nonempty_Ioo.mpr hab) hn (trim_inside h ha hab hz hb) hi
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,← intervalIntegral.integral_of_le hab.le]
  exact (flux_bound h hz hab.le hi he).trans_eq (by rw [hb,zero_mul])

lemma infinite_piece (h : Regular f) (ha : 0 ≤ a) (hz : f a = 0)
    (hi : Integrable (cost U f)) (hn : ∀ s ∈ Ioi a, f s ≠ 0)
    (he : ∀ s ∈ Ioi a, residual U f s * f s ≤ 0) : Piece U (trim f (Ioi a)) := by
  apply trim_piece h isOpen_Ioi (Ioi_subset_Ioi ha) nonempty_Ioi hn
    (trim_tail h ha (Or.inl hz)) hi
  by_contra! hp
  obtain ⟨δ,hd,ht⟩ := exists_between hp
  obtain ⟨r,hr⟩ := eventually_atTop.1 ((intervalIntegral_tendsto_integral_Ioi a hi.integrableOn
    tendsto_id).eventually (lt_mem_nhds ht))
  have hw : Integrable (fun s => f s * deriv f s) := h.size.mass.integrable_mul h.size.der
  obtain ⟨b,hb,hc⟩ := small_tail hw hd (max r a)
  have hs := (max_lt_iff.mp hb)
  have hh := flux_bound h (Or.inl hz) hs.2.le hi (fun s hx => he s hx.1)
  exact (hr b hs.1.le).not_ge (hh.trans ((le_abs_self _).trans hc.le))

end Tangential.NeumannGap

