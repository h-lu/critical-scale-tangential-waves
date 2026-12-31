module
public import Proofs.Tangent.Boundary

/-! The centered pulse has no even bounded Jacobi mode. Thus the
maximum on a long window lies at a trough, where its normal derivative
controls its size. -/
public noncomputable section
namespace Tangential.Tangent
open Set Filter Tail Real
open scoped Topology
variable {c : Cells} {T b : ℝ} {W v : Field}

lemma Motion.clamp (h : Motion c T W v) (hc : c.Lines) :
    ∃ g : Field, NormalDecay g ∧ EqOn g (field W v T) (window T) := by
  let f : Field := fun p => max (-(T/2)) (min (T/2) p.2)
  have ht := half_pos h.wave.2.1
  have hf : NormalBound f := NormalBound.bounded (B:=T/2) (by unfold f; fun_prop)
    (fun x => abs_le.mpr ⟨le_max_left ..,max_le (neg_le_self ht.le) (min_le_left ..)⟩)
  have hw := (h.cell.core hc.isUpper h.period).second
  refine ⟨_,h.core.decay.add ((hw.decay.mul_left hf).scale (-1/T)),fun x hx => ?_⟩
  have he : f x = x.2 := by
    unfold f
    rw [min_eq_right (abs_le.mp hx).2,max_eq_right (abs_le.mp hx).1]
  change v x + -1/T*(f x * dy W x) = _
  rw [he]
  rfl

lemma trough_strip (hc : c.Lines) (hq : c.PulseStatement) :
    ∃ b : ℝ, 0 < b ∧ b ≤ 1 ∧ ∀ᶠ T in atTop, 2 < T ∧ ∀ W, Wave c.upper W T →
      ∀ p : Pt, T/2-1 ≤ p.2 → p.2 ≤ T/2 → 4*b ≤ chord c W W p := by
  obtain ⟨C,r,hC,hr,he⟩ := hc.end_estimate hq
  have hp := hc.isUpper.pos 0
  have ht : Tendsto (fun T : ℝ => C*exp (-r*(T/2-1))) atTop (𝓝 0) := by
    have hs := tendsto_exp_atBot.comp ((tendsto_atTop_add_const_right atTop (-1:ℝ) (tendsto_id.atTop_div_const
      (by norm_num : (0:ℝ) < 2))).const_mul_atTop_of_neg (neg_neg_of_pos hr))
    simpa only [Function.comp_apply,id_eq,mul_zero,sub_eq_add_neg] using hs.const_mul C
  refine ⟨min 1 (c.upper 0/4),by positivity,min_le_left ..,?_⟩
  filter_upwards [he,eventually_gt_atTop (2:ℝ),ht.eventually (gt_mem_nhds (half_pos hp))]
    with T hh hT h
  refine ⟨hT,fun W hw p hp₁ hp₂ => ?_⟩
  have hh' := hh W (.inl hw) p (abs_le.mpr ⟨by linarith,hp₂⟩)
  have hl : W p ≤ C*exp (-r*(T/2-1)) := (le_abs_self _).trans (hh'.trans
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonpos_left
      (hp₁.trans (le_abs_self _)) (neg_nonpos.mpr hr.le))) hC.le))
  unfold chord
  linarith only [hl,h,min_le_right (1:ℝ) (c.upper 0/4),hc.isUpper.minimum p.1]

lemma control (hc : c.Lines) (hq : c.PulseStatement) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ T in atTop, ∀ W v, Motion c T W v →
      ∀ M : ℝ, 0 < M → (∀ s, |dy (dy W) (s,T/2)| ≤ M) →
        Uniform (window T) (field W v T) (M/b) := by
  obtain ⟨b,hb,hb',hh⟩ := trough_strip hc hq
  refine ⟨b,hb,?_⟩
  filter_upwards [hh,hc.exclude_center hq] with T ht he W v h M hM hm
  have hd := h.chord_field hc
  obtain ⟨g,hg,eq⟩ := h.clamp hc
  by_contra hn
  have hn' : ¬Uniform (window T) g (M/b) := fun hh' => hn fun x hx => (congrArg abs (eq hx)).symm.le.trans (hh' x hx)
  obtain ⟨p,hp,hp',hmax⟩ := hg.window_peak (by positivity) hn'
  rw [eq hp] at hp'
  let D := field W v T
  have h0 : 0 < |D p| := (div_pos hM hb).trans hp'
  let E := (D p)⁻¹ • D
  have hE : ChordField c T W W E := hd.smul _
  have h1 : E p = 1 := inv_mul_cancel₀ (abs_pos.mp h0)
  have hu : Uniform (window T) E 1 := by
    intro x hx
    have hm' := hmax x hx
    rw [eq hx,eq hp] at hm'
    simp only [E,Pi.smul_apply,smul_eq_mul,abs_mul,abs_inv]
    exact (inv_mul_le_iff₀ h0).mpr (by rw [mul_one]; exact hm')
  have hs : |p.2| = T/2 := by
    by_contra hh'
    have hi : |p.2| < T/2 := lt_of_le_of_ne hp hh'
    have hl : IsLocalMax E p := by
      filter_upwards [(continuous_snd.abs.continuousAt (x:=p)).eventually
        (ge_mem_nhds hi)] with x hx
      exact ((le_abs_self _).trans (hu _ hx)).trans_eq h1.symm
    have hL := lap_nonpos hE.reg.continuous.continuousAt hl
    rw [hE.eq,h1,mul_one] at hL
    exact he _ _ _ hE hu _ hp hL h1
  have hp'' : E (p.1,T/2) = 1 := by
    rw [← hs]
    rcases le_total 0 p.2 with hz|hz
    · rwa [abs_of_nonneg hz]
    rw [abs_of_nonpos hz,hE.even]
    exact h1
  have ht' := ht.1
  have ha : b ≤ dy E (p.1,T/2) := by
    refine boundary (L:=T/2) (s:=p.1) hb hb' (smooth_swap hE.reg) ?_ ?_ hp''
    · intro x hx hx'
      exact (le_abs_self _).trans (hu (x.2,x.1) (abs_le.mpr ⟨by
        change -(T/2) ≤ x.1; linarith,hx'⟩))
    intro x hx hx' hy
    rw [lap_swap,hE.eq]
    exact mul_le_mul_of_nonneg_right (ht.2 _ h.wave (x.2,x.1) hx hx') hy.le
  unfold E at ha
  rw [dy_smul,Pi.smul_apply,smul_eq_mul,h.dy_at] at ha
  have hy := ha.trans (le_abs_self _)
  rw [abs_mul,abs_inv,abs_div,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2),
    le_inv_mul_iff₀ h0] at hy
  have hl : M < |D p| * b := (div_lt_iff₀ hb).mp hp'
  linarith only [hl,hy,hm p.1,hM]

end Tangential.Tangent
