module
public import Proofs.Inertia.Domain

/-! Negative form values force positive mass on the first representative. No quotient identification of jets is assumed. -/
@[expose] public noncomputable section
namespace Tangential.Inertia
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation DeformGap
open WholeGap

variable {Z U f g : Field} {T β η : ℝ} {t : Option ℝ} {v w : Jet}

lemma zero_ae (hf : L2Cell t f) (hm : sqMass (region t) f ≤ 0) :
    f =ᵐ[volume.restrict (region t)] 0 := by
  apply massNorm_zero hf
  exact Real.sqrt_eq_zero_of_nonpos hm

lemma Link.zero (h : Link Z f g) (hf : f =ᵐ[volume.restrict (region t)] 0) :
    g =ᵐ[volume.restrict (region t)] 0 := by
  have hh := ae_restrict_of_ae (s:=region t) h
  rw [measure_region] at hf hh ⊢
  have hz : ∀ᵐ z ∂volume.restrict (spanZ t), ∀ᵐ s : ℝ, f (s,z) = 0 :=
    Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hf)
  have hp : ∀ᵐ z ∂volume.restrict (spanZ t), proj Z f z = 0 := by
    filter_upwards [hz] with z h0
    exact integral_eq_zero_of_ae (h0.mono fun s hs => by simp [hs])
  have he : ∀ᵐ p : Pt ∂volume.prod (volume.restrict (spanZ t)), proj Z f p.2 = 0 :=
    Measure.quasiMeasurePreserving_snd.ae hp
  filter_upwards [hf,hh,he] with p hf hg hp
  simp only [hg,reflect,hp,hf,Pi.zero_apply,mul_zero,zero_mul,sub_self]

lemma q_ge (h : f =ᵐ[volume.restrict (region t)] 0) (he : v.1 = f) :
    0 ≤ cellQ t U v := by
  subst f
  rw [q_eq]
  apply integral_nonneg_of_ae
  filter_upwards [h] with p hp
  simp only [density,hp,Pi.zero_apply,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero,one_mul]
  positivity

lemma both_ge (hη : η ∈ Icc (0:ℝ) 1) (hv : Confined (region t) v) (h : Link Z v.1 w.1)
    (hm : sqMass (region t) v.1 ≤ 0) :
    0 ≤ mean η (cellQ t U v) (cellQ t U w) := by
  have hz := zero_ae hv.1.1 hm
  exact add_nonneg (mul_nonneg (by linarith [hη.1]) (q_ge hz rfl))
    (mul_nonneg (by linarith [hη.2]) (q_ge (h.zero hz) rfl))

lemma real_positive (hη : η ∈ Icc (0:ℝ) 1) {x : Double} (hx : planeD Z x)
    (h : realQ U η x < 0) : 0 < planeMass x := by
  by_contra! hm
  exact h.not_ge (both_ge (t:=none) (v:=x.1) (w:=x.2) hη hx.1.2.1 hx.2.2 hm)

lemma parts (T : ℝ) (U : Field) (η : ℝ) (x : CDouble) :
    complexQ T U η x =
      mean η (cellQ (some T) U (reJet x.1)) (cellQ (some T) U (reJet x.2)) +
      mean η (cellQ (some T) U (imJet x.1)) (cellQ (some T) U (imJet x.2)) := by
  unfold complexQ mean twistQ
  ring

lemma complex_positive (hη : η ∈ Icc (0:ℝ) 1) {x : CDouble} (hx : twistD T β Z x)
    (h : complexQ T U η x < 0) : 0 < cMass T x := by
  by_contra! hm
  rw [parts] at h
  have hh := (add_eq_zero_iff_of_nonneg (CellForm.mass_nonneg (some T) (reJet x.1))
    (CellForm.mass_nonneg (some T) (imJet x.1))).mp
      (le_antisymm hm (add_nonneg (CellForm.mass_nonneg ..) (CellForm.mass_nonneg ..)))
  exact h.not_ge (add_nonneg
    (both_ge (t:=some T) (v:=reJet x.1) (w:=reJet x.2) hη hx.1.real.2 hx.2.2.1 hh.1.le)
    (both_ge (t:=some T) (v:=imJet x.1) (w:=imJet x.2) hη hx.1.imag.2 hx.2.2.2 hh.2.le))

end Tangential.Inertia

