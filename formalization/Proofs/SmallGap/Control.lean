module
public import Proofs.SmallGap.Approx

/-! Section orthogonality with a nearly harmonic vector eliminates all three small Fourier coefficients. -/
@[expose] public noncomputable section
namespace Tangential.SmallGap
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open EvenGap

open HalfGap
variable {c : Cells} {T : ℝ} {v : Jet} {F : Field}
  {ι : Type} {l : Filter ι} {X : ι → Field} {δ : ℝ}

lemma factor_zero (hv : CellForm (some T) v) (ho : Orth (slab T) F v.1)
    (q : Line) (hi : L2Cell (some T) (transverse q * F)) :
    pair (some T) (transverse q * F) v.1 = 0 := by
  have h : Orth (slab T) (transverse q * F) v.1 := by
    filter_upwards [ho] with z hz hm
    simp only [Pi.mul_apply,transverse,mul_assoc,integral_const_mul,hz hm,mul_zero]
  exact h.on_slab (hi.integrable_mul hv.l2)

def Close (c : Cells) (l : Filter ι) (X : ι → Field) :=
  (∀ᶠ i in l, L2Cell (some c.LStar) (X i)) ∧
  Tendsto (fun i => massNorm (some c.LStar) (dy (c.harmonic 1) - X i)) l (𝓝 0)

lemma coefficient (hc : c.Lines) (h : Close c l X) (j : ℤ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ v, CellForm (some c.LStar) v → Orth (slab c.LStar) (X i) v.1 →
      pair (some c.LStar) v.1 (c.harmonic j)^2 ≤ cellMass (some c.LStar) v * ε^2 := by
  obtain ⟨r,hr,he⟩ := (eventually_mem_nhdsWithin.and
    ((err_limit hc j).eventually (gt_mem_nhds (half_pos hε)))).exists
  have hm := mult_test hc j hr
  obtain ⟨C,hC⟩ := periodic_bound hc.LStar_pos hm.1 hm.2
  let q := transverse (mult c j r)
  have hq : Continuous q := hm.1.comp continuous_snd
  have hcq : ∀ p, |q p| ≤ C := fun p => hC p.2
  have ht := h.2.const_mul C
  rw [mul_zero] at ht
  filter_upwards [h.1,ht.eventually (gt_mem_nhds (half_pos hε))] with i hi hs v hv ho
  have hy := (hc.harmonic_core 1).second.l2
  have hj := (hc.harmonic_mode j).l2
  have hd := (massNorm_mul hi hq hcq).1
  have hu := massNorm_mul (hy.sub hi) hq hcq
  have hw : massNorm (some c.LStar) (c.harmonic j - q * X i) ≤ ε := by
    rw [show c.harmonic j - q * X i = err c j r + q * (dy (c.harmonic 1) - X i) by
      change _ = c.harmonic j - q * _ + _
      rw [mul_sub,sub_add_sub_cancel]]
    apply (massNorm_add (hj.sub (massNorm_mul hy hq hcq).1) hu.1).trans
    exact (add_le_add he.le (hu.2.trans hs.le)).trans_eq (add_halves _)
  have hh := pair_sq_bound (hj.sub hd) hv
  rw [pair_comm,pair_sub hj hd hv.l2,factor_zero hv ho _ hd,sub_zero,pair_comm _ (c.harmonic j),
    ← massNorm_sq] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (massNorm_nonneg _ _) hw 2)
    (integral_nonneg fun _ => sq_nonneg _))

lemma fixed (hc : c.Lines) (h : Close c l X) (hd : 0 < δ) (hb : Bound c δ) :
    ∀ᶠ i in l, ∀ v, CellForm (some c.LStar) v → Orth (slab c.LStar) (X i) v.1 →
      δ/2 * cellMass (some c.LStar) v ≤ cellQ (some c.LStar) (liftLine c.lower) v := by
  have hp := add_pos hd hc.a_pos
  let ε := Real.sqrt (δ/(6*(δ+c.a)))
  have he : 0 < ε := by unfold ε; positivity
  have heq : (δ+c.a) * (3 * ε^2) = δ/2 := by
    rw [show ε^2 = δ/(6*(δ+c.a)) from Real.sq_sqrt (by positivity)]
    field_simp
    ring
  filter_upwards [coefficient hc h 0 he,coefficient hc h 1 he,coefficient hc h (-1) he]
    with i h0 h1 h2 v hv ho
  have hle : ∑ j ∈ low, pair (some c.LStar) v.1 (c.harmonic j)^2 ≤
      (3 * ε^2) * cellMass (some c.LStar) v := by
    simp [low]
    linarith only [h0 v hv ho,h1 v hv ho,h2 v hv ho]
  have hle' := mul_le_mul_of_nonneg_left hle hp.le
  rw [← mul_assoc,heq] at hle'
  linarith only [hb v hv,hle']

end Tangential.SmallGap

