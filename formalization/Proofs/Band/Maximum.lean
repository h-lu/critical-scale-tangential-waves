module
public import Proofs.Band.Edge

/-! A uniform pinned inverse estimate. Rotate the complex field to
the positive real direction at a maximum. When it lies at a seam the
two outward derivative estimates test its derivative mismatch. -/
@[expose] public noncomputable section
namespace Tangential.Band
open Set Filter MeasureTheory Floquet Twist
open scoped ContDiff
variable {c : Cells} {T ε B : ℝ} {W : Field} {u v : CField} {m : ℂ}

def size (T : ℝ) (v : CField) (B : ℝ) := ∀ p ∈ window T, ‖v p‖ ≤ B

lemma peak (h : RapidField v) (p : Pt) (hp : p ∈ window T) (hn : v p ≠ 0) :
    ∃ q ∈ window T, v q ≠ 0 ∧ size T v ‖v q‖ := by
  have hd : NormalDecay (dot v v) :=
    (h.1.decay.prod h.1.decay).add (h.2.decay.prod h.2.decay)
  have hm (p : Pt) : |dot v v p| = ‖v p‖^2 := by rw [dot_sq,abs_of_nonneg (sq_nonneg _)]
  have hh : ¬Uniform (window T) (dot v v) 0 := by
    intro he
    have ha := he p hp
    rw [hm] at ha
    exact (sq_pos_of_pos (norm_pos_iff.mpr hn)).not_ge ha
  obtain ⟨q,hq,hq',hB⟩ := hd.window_peak le_rfl hh
  simp_rw [hm] at hq' hB
  refine ⟨q,hq,fun he => ?_,fun x hx => le_of_sq_le_sq (hB x hx) (norm_nonneg _)⟩
  simp [he] at hq'

structure Pinned (c : Cells) (T B : ℝ) (W : Field) (m : ℂ) (v : CField) : Prop where
  wave : Wave c.upper W T
  unit : ‖m‖ = 1
  reg : RapidField v
  value : v pin = 0
  seam : ∀ s, v (s,T/2) = m*v (s,-(T/2))
  jump : ∀ s, ‖cdy v (s,T/2) - m*cdy v (s,-(T/2))‖ ≤ B
  source : ∀ z : ℂ, Uniform (window T) (err c W (Complex.re ∘ (z • v))) (‖z‖*B)

namespace Pinned
variable (h : Pinned c T B W m v)
include h

lemma approx (z : ℂ) (hu : ∀ p ∈ window T, ‖z‖*‖v p‖ ≤ 1) (hb : ‖z‖*B ≤ ε) :
    Approx c T ε W (Complex.re ∘ (z • v)) := by
  refine ⟨h.wave,c2 (h.reg.smul z).1.smooth,fun p hp => ?_,?_,
    fun p hp => (h.source z p hp).trans hb⟩
  · exact (Complex.abs_re_le_norm _).trans (by rw [Pi.smul_apply,norm_smul]; exact hu p hp)
  simp [h.value]

lemma seam_bound (hc : Control c T ε) (s : ℝ) (hs : v (s,T/2) ≠ 0)
    (hu : size T v ‖v (s,T/2)‖) : ε * ‖v (s,T/2)‖ ≤ B := by
  by_contra! hh
  let z := (v (s,T/2))⁻¹
  have hz : ‖z‖*B < ε := by
    rw [show z = _ from rfl,norm_inv,inv_mul_lt_iff₀ (norm_pos_iff.mpr hs),mul_comm]
    exact hh
  have hm : ‖z*m‖ = ‖z‖ := by rw [norm_mul,h.unit,mul_one]
  have ha (p) (hp : p ∈ window T) : ‖z‖*‖v p‖ ≤ 1 := by
    rw [show z = _ from rfl,norm_inv,inv_mul_le_iff₀ (norm_pos_iff.mpr hs),mul_one]
    exact hu p hp
  have h1 := h.approx z ha hz.le
  have h2 := h.approx (ε:=ε) (z*m) (by simpa only [hm] using ha) (by rw [hm]; exact hz.le)
  have hr := hc.right h.wave h1.reg h1.size h1.residual s (by
    simp only [Function.comp_apply,Pi.smul_apply,smul_eq_mul,z,inv_mul_cancel₀ hs,Complex.one_re])
  have hl := hc.left h.wave h2.reg h2.size h2.residual (s:=s) (by
    simp only [Function.comp_apply,Pi.smul_apply,smul_eq_mul,mul_assoc,← h.seam,z,
      inv_mul_cancel₀ hs,Complex.one_re])
  rw [← re_cdy (h.reg.smul z).diff] at hr
  rw [← re_cdy (h.reg.smul (z*m)).diff] at hl
  have he (w : ℂ) (p : Pt) : cdy (w • v) p = w*cdy v p :=
    congrFun (congrArg (fun j : CJet => j.2.2) (cjet_smul w v)) p
  rw [Function.comp_apply,he] at hr hl
  have hf := mul_le_mul_of_nonneg_left (h.jump s) (norm_nonneg z)
  rw [← norm_mul,mul_sub,← mul_assoc] at hf
  have ht := (Complex.re_le_norm _).trans (hf.trans hz.le)
  rw [Complex.sub_re] at ht
  linarith only [ht,hr,hl,hc.pos]

lemma bound (hc : Control c T ε) (p : Pt) (hp : p ∈ window T) :
    ε * ‖v p‖ ≤ B := by
  have hb : 0 ≤ B := (norm_nonneg _).trans (h.jump 0)
  by_cases he : v p = 0
  · simpa [he] using hb
  obtain ⟨q,hq,hn,hu⟩ := peak h.reg p hp he
  apply (mul_le_mul_of_nonneg_left (hu p hp) hc.pos.le).trans
  rcases lt_or_eq_of_le (show |q.2| ≤ T/2 from hq) with hi|hi
  · by_contra! hh
    have ha : ∀ p ∈ window T, ‖(v q)⁻¹‖*‖v p‖ ≤ 1 := by
      intro y hy
      rw [norm_inv,inv_mul_le_iff₀ (norm_pos_iff.mpr hn),mul_one]
      exact hu y hy
    have h1 := h.approx _ ha (ε:=ε) (by
      rw [norm_inv,inv_mul_le_iff₀ (norm_pos_iff.mpr hn),mul_comm]; exact hh.le)
    exact hc.center h1 q hi (by simp [hn])
  have hm : ‖v (q.1,T/2)‖ = ‖v q‖ := by
    rcases le_total 0 q.2 with hz|hz
    · rw [← hi,abs_of_nonneg hz]
    rw [h.seam,norm_mul,h.unit,one_mul,← hi,abs_of_nonpos hz,neg_neg]
  rw [← hm] at hu ⊢
  exact h.seam_bound hc _ (norm_pos_iff.mp (hm.symm ▸ norm_pos_iff.mpr hn)) hu

end Pinned
end Tangential.Band
