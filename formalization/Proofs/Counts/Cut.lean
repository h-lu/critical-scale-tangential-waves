module
public import Proofs.Counts.Lower

/-! Tangential localization of a negative direction. -/
@[expose] public noncomputable section
namespace Tangential
open Set Filter MeasureTheory
open scoped Topology ContDiff

def cutJet (p : Line) (v : Jet) : Jet :=
  (transverse p*v.1, transverse p*v.2.1, transverse (deriv p)*v.1+transverse p*v.2.2)

variable {t : Option ℝ} {U : Field} {v : Jet} {p q : ℕ → Line} {a b : ℝ}

lemma BoundedLimit.mul (hp : BoundedLimit p a) (hq : BoundedLimit q b) :
    BoundedLimit (fun n z => p n z * q n z) (a*b) := by
  obtain ⟨C,hC⟩ := hp.2.1
  obtain ⟨D,hD⟩ := hq.2.1
  refine ⟨fun n => (hp.1 n).mul (hq.1 n),⟨C*D,fun n z => ?_⟩,
    fun z => (hp.2.2 z).mul (hq.2.2 z)⟩
  simp only [abs_mul]
  exact mul_le_mul (hC n z) (hD n z) (abs_nonneg _) ((abs_nonneg _).trans (hC n z))

lemma BoundedLimit.limit {f : Field} (hp : BoundedLimit p a) (hf : IntegrableOn f (region t)) :
    Tendsto (fun n => ∫ x in region t, f x * p n x.2)
      atTop (𝓝 ((∫ x in region t, f x)*a)) := by
  simpa [tensor] using tensor_limit hf (BoundedLimit.const 1) hp

lemma BoundedLimit.integrable {f : Field} (hp : BoundedLimit p a)
    (hf : IntegrableOn f (region t)) (n : ℕ) :
    IntegrableOn (fun x => f x * p n x.2) (region t) := by
  obtain ⟨C,hC⟩ := hp.2.1
  refine (hf.abs.mul_const C).mono'
    (hf.aestronglyMeasurable.mul ((hp.1 n).comp continuous_snd).aestronglyMeasurable) ?_
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_left (hC _ _) (abs_nonneg _)

lemma compactLine.bounded {p : Line} (hp : compactLine p) : BoundedField (transverse p) := by
  obtain ⟨C,hC⟩ := hp.2.exists_bound_of_continuous hp.1.continuous
  exact ⟨C,fun x _ => hC x.2⟩

lemma form_of_pair (hx : FormPartial t (1,0) v.1 v.2.1)
    (hy : FormPartial t (0,1) v.1 v.2.2) (hw : L2Cell t (normalWeight*v.1)) : CellForm t v :=
  cellForm_iff.mpr ⟨weak_jet_iff.mpr ⟨hx.weak,hy.weak⟩,confined_iff.mpr
    ⟨⟨hx.valL2,hx.derL2,hy.derL2⟩,hw⟩,hx.val,hx.der,hy.der⟩

lemma CellForm.cut (hv : CellForm none v) {p : Line} (hp : compactLine p) :
    CellForm none (cutJet p v) := by
  have hs : ContDiff ℝ 1 (transverse p) := (hp.1.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).comp contDiff_snd
  have ha : Allowed none (transverse p) := trivial
  have hx := (Multiplier.x hs ha hp.bounded
    (by rw [dx_transverse]; exact bounded_const 0)).mul hv.pair.1
  rw [dx_transverse,zero_mul,zero_add] at hx
  refine form_of_pair hx ((Multiplier.y hs ha hp.bounded hp.der.bounded).mul hv.pair.2) ?_
  change L2Cell _ (normalWeight * (transverse p * v.1))
  rw [mul_left_comm]
  exact hp.bounded.l2_mul hs.continuous (confined_iff.mp hv.2.1).2

lemma cut_energy (hu : Matched U) (hv : CellForm none v) :
    Tendsto (fun n => cellQ none U (cutJet (cutoff n) v)) atTop (𝓝 (cellQ none U v)) := by
  have h1 := cutoff_lim.mul cutoff_lim
  have h2 := cutoff_der_lim.mul cutoff_der_lim
  have h3 := cutoff_der_lim.mul cutoff_lim
  have hi := hv.int_density hu
  have hj := hv.int_mass
  have hk : IntegrableOn (fun x => 2*v.1 x*v.2.2 x) (region none) :=
    (hv.l2.const_mul (2:ℝ)).integrable_mul hv.2.1.1.2.2
  have h := ((h1.limit hi).add (h2.limit hj)).add (h3.limit hk)
  simp only [mul_one,mul_zero,add_zero] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [q_eq,← integral_add (h1.integrable hi n) (h2.integrable hj n)]
  have hadd : IntegrableOn (fun x => density U v x * (cutoff n x.2 * cutoff n x.2) +
      v.1 x ^ 2 * (deriv (cutoff n) x.2 * deriv (cutoff n) x.2)) (region none) :=
    (h1.integrable hi n).add (h2.integrable hj n)
  rw [← integral_add hadd (h3.integrable hk n)]
  apply integral_congr_ae
  filter_upwards with x
  simp only [density,cutJet,Pi.mul_apply,transverse,Pi.add_apply]; ring

lemma CellForm.mass_pos_of_neg (hv : CellForm t v) (h : cellQ t U v < 0) :
    0 < cellMass t v := by
  by_contra! hn
  have hz : (fun x => v.1 x ^ 2) =ᵐ[volume.restrict (region t)] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg (v.1 x)) hv.int_mass).mp
      (le_antisymm hn (mass_nonneg _ _))
  apply h.not_ge
  rw [q_eq]
  apply integral_nonneg_of_ae
  filter_upwards [hz] with x hx
  change v.1 x^2 = 0 at hx
  simp only [density,hx,mul_zero,add_zero,one_mul,Pi.zero_apply]
  positivity

end Tangential

