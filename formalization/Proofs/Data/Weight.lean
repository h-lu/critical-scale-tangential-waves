module
public import Proofs.Data.Axis

/-! Cut down the tangential growth by a smooth integrable weight of
arbitrarily small positive logarithmic slope. -/
@[expose] public noncomputable section
namespace Tangential.Data
open MeasureTheory Set Rates Filter
open scoped ContDiff
variable {d ν : ℝ} {p : Line} {D : Field}

def shade (d : ℝ) : Line := fun z => Real.exp (-d*Real.sqrt (1+z^2))

lemma shade_reg (d : ℝ) : ContDiff ℝ 1 (shade d) := by
  have h : ContDiff ℝ 1 (fun z : ℝ => Real.sqrt (1+z^2)) :=
    (contDiff_const.add (contDiff_id.pow 2)).sqrt (by intro z; change 1+z^2 ≠ 0; positivity)
  exact (contDiff_const.mul h).exp

lemma shade_deriv (d z : ℝ) :
    HasDerivAt (shade d) (shade d z*(-d*(z/Real.sqrt (1+z^2)))) z := by
  convert (((((hasDerivAt_id' z).fun_pow 2).const_add 1).sqrt
    (by positivity)).const_mul (-d)).exp using 1 <;> try rfl
  simp only [shade,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  ring

lemma shade_le (hd : 0 < d) (z : ℝ) : shade d z ≤ Real.exp (-d*|z|) :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
    (Real.le_sqrt_of_sq_le (by rw [sq_abs]; linarith)) (neg_nonpos.mpr hd.le))

lemma shade_weight (hd : 0 < d) : Weight none (shade d) d := by
  have hp (z) : 0 < shade d z := Real.exp_pos _
  refine ⟨shade_reg d,hp,fun z => Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd.le) (Real.sqrt_nonneg _)),?_,?_,trivial⟩
  · intro z
    have hs : |z| ≤ Real.sqrt (1+z^2) := Real.le_sqrt_of_sq_le (by rw [sq_abs]; linarith)
    have ht : 0 < Real.sqrt (1+z^2) := by positivity
    rw [(shade_deriv d z).deriv,abs_mul,abs_mul,abs_div,abs_neg,abs_of_pos hd,
      abs_of_pos ht,abs_of_pos (hp _),mul_comm d (shade d z)]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hd.le
      ((div_le_one ht).mpr hs)) (hp _).le
  · apply Integrable.integrableOn
    apply (exp_abs_int hd).mono' (shade_reg d).continuous.aestronglyMeasurable
    exact Eventually.of_forall fun z => by rw [Real.norm_eq_abs,abs_of_pos (hp _)]; exact shade_le hd z

lemma localize (h : Tilted ν (fun _ : Unit => D)) (hc : Continuous D)
    (hp : Continuous p) {C : ℝ} (hC : 0 < C)
    (hh : ∀ z, |p z| ≤ C*Real.exp (-d*|z|)) (hd : ν < d) :
    Localized none (transverse p * D) := by
  have he (b : ℝ) (hb : 0 < b) : ∃ M : ℝ, 0 < M ∧ ∀ x : Pt,
      |(transverse p * D) x| ≤ M*Real.exp (-b*|x.1|)*Real.exp (-(d-ν)*|x.2|) := by
    obtain ⟨A,hA,ha⟩ := h b hb
    refine ⟨C*A,by positivity,fun x => ?_⟩
    rw [Pi.mul_apply,abs_mul]
    refine (mul_le_mul (hh x.2) (ha () x) (abs_nonneg _) (by positivity)).trans_eq ?_
    rw [mul_mul_mul_comm,← Real.exp_add,mul_assoc (C*A),← Real.exp_add]
    congr 2; ring
  refine ⟨⟨(hp.comp continuous_snd).mul hc,?_⟩,?_⟩
  · obtain ⟨M,hM,hm⟩ := he 1 one_pos
    refine ⟨0,le_rfl,M,hM,fun _ x => ?_⟩
    rw [zero_mul,Real.exp_zero,mul_one]
    refine (hm x).trans ((mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (abs_nonneg _)))).trans ?_)
    exact mul_le_of_le_one_right hM.le (Real.exp_le_one_iff.mpr (by simp))
  · intro b hb
    obtain ⟨M,hM,hm⟩ := he b hb
    refine ⟨fun z => M*Real.exp (-(d-ν)*|z|),
      ((exp_abs_int (sub_pos.mpr hd)).const_mul M).integrableOn,fun x => ?_⟩
    exact (hm x).trans_eq (by ring)

lemma first (hd : 0 < d) (hν : ν < d) (h : Higher (Tilted ν) 1 (fun _ : Unit => D)) :
    FirstLocalized none (transverse (shade d)*D) := by
  have hp := shade_weight hd
  have hh (z : ℝ) : |shade d z| ≤ 1*Real.exp (-d*|z|) := by
    rw [abs_of_pos (hp.pos _),one_mul]; exact shade_le hd z
  have hl {f : Field} (hf : Higher (Tilted ν) 0 (fun _ : Unit => f)) :=
    localize hf.2 (hf.1 ()).continuous hp.smooth.continuous one_pos hh hν
  have hf : Differentiable ℝ D := h.diff ()
  refine ⟨hp.diff.mul hf,hl h.1,?_,?_⟩
  · rw [dx_mul hp.diff hf,dx_transverse,zero_mul,zero_add]
    exact hl h.2.1
  rw [dy_mul hp.diff hf,dy_transverse]
  exact (localize h.1.2 (h.1.1 ()).continuous (hp.smooth.continuous_deriv le_rfl) hd
    (fun z => (hp.slope z).trans (mul_le_mul_of_nonneg_left (shade_le hd z) hd.le)) hν).add
    (hl h.2.2)

end Tangential.Data
