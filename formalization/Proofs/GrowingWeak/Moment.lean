module
public import Proofs.GrowingWeak.Parts

/-! Weak section moments, their derivatives and a local mass bound. -/
@[expose] public noncomputable section
namespace Tangential.GrowingWeak
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation

def moment (f : Field) (p : Line) : Line := fun z => ∫ s, f (s,z)*p s
def testValue (u : Field) (p q : Line) := ∫ x, u x * tensor p q x

variable {u : Jet} {f g : Field} {p q : Line} {S : Set ℝ}

lemma moment_int (hv : OnStrips f) (hp : MemLp p 2) (hq : compactLine q) :
    Integrable (fun z => moment f p z * q z) ∧
      testValue f p q = ∫ z, moment f p z * q z := by
  have hh := (of_tensor hp hq).int hv
  have he (z) : (∫ s, (f*tensor p q) (s,z)) = moment f p z * q z := by
    simp only [moment,Pi.mul_apply,tensor,← integral_mul_const,mul_assoc]
  have hi := hh.integral_prod_right
  have ha := integral_prod_symm (f*tensor p q) hh
  simp only [he] at hi ha
  exact ⟨hi,ha⟩

lemma moment_loc (hv : OnStrips f) (hp : MemLp p 2) :
    LocallyIntegrable (moment f p) volume := by
  apply locallyIntegrable_iff.mpr
  intro K hK
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn continuous_id'.continuousOn
  let T := |B|+1
  have hs : K ⊆ Ioo (-T) T := by
    intro z hz
    apply abs_lt.mp
    simpa only [Real.norm_eq_abs] using ((hB z hz).trans (le_abs_self _)).trans_lt (lt_add_one _)
  have hq : MemLp (fun _ => (1:ℝ)) 2 (volume.restrict (Ioo (-T) T)) :=
    memLp_const _
  have hh := hv T (by unfold T; positivity)
  rw [band_prod] at hh
  have h1 : MemLp (liftLine p) 2 (volume.prod (volume.restrict (Ioo (-T) T))) :=
    (memLp_two_iff_integrable_sq hp.aestronglyMeasurable.comp_fst).mpr
      (by simpa only [liftLine,one_pow,mul_one] using hp.integrable_sq.mul_prod hq.integrable_sq)
  exact ((hh.integrable_mul h1).integral_prod_right).mono_measure (Measure.restrict_mono hs le_rfl)

lemma moment_der (hv : localForm u) (hp : MemLp p 2) (hd : ContDiff ℝ ∞ p) :
    LineForm.Weak (moment u.1 p) (moment u.2.2 p) := by
  refine (LineForm.weak_iff (moment_loc (val hv) hp) (moment_loc (snd hv) hp)).mpr fun q => ?_
  have hq : compactLine q.val := q.property
  have h0 : ContDiff ℝ ∞ (tensor p q.val) := (hd.comp contDiff_fst).mul (hq.1.comp contDiff_snd)
  have he := by_parts_y hv h0 (of_tensor hp hq) (by rw [dy_tensor]; exact of_tensor hp hq.der)
  rw [dy_tensor] at he
  change testValue u.2.2 p q.val = -testValue u.1 p (deriv q.val) at he
  rw [(moment_int (val hv) hp hq.der).2,(moment_int (snd hv) hp hq).2] at he
  simpa only [mul_comm] using neg_eq_iff_eq_neg.mp he.symm

lemma moment_bound (hf : MemLp f 2 (volume.prod (volume.restrict S))) (hp : MemLp p 2)
    (hn : (∫ s, p s * p s) = 1) :
    IntegrableOn (fun z => moment f p z ^ 2) S ∧
    (∫ z in S, moment f p z ^ 2) ≤ ∫ x, f x ^ 2 ∂volume.prod (volume.restrict S) := by
  have hm : AEStronglyMeasurable (moment f p) (volume.restrict S) :=
    ((hf.aestronglyMeasurable.mul hp.aestronglyMeasurable.comp_fst).comp_quasiMeasurePreserving
      Measure.measurePreserving_swap.quasiMeasurePreserving).integral_prod_right'
  have h1 : ∀ᵐ z ∂volume.restrict S, moment f p z ^ 2 ≤ ∫ s, f (s,z)^2 := by
    filter_upwards [hf.aestronglyMeasurable.prodMk_right,hf.integrable_sq.prod_left_ae] with z h h'
    exact coeff_sq ((memLp_two_iff_integrable_sq h).mpr h') hp hn
  have h2 := hf.integrable_sq.integral_prod_right
  have hi : IntegrableOn (fun z => moment f p z ^ 2) S := by
    apply h2.mono' (hm.pow 2)
    filter_upwards [h1] with z h
    change ‖moment f p z ^ 2‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact h
  rw [integral_prod_symm _ hf.integrable_sq]
  exact ⟨hi,integral_mono_ae hi h2 h1⟩

end Tangential.GrowingWeak

