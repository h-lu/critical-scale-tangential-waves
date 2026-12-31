module
public import Proofs.Rigidity.One
public import Proofs.Pulse.Symmetry

/-! Selecting the same small positive Gaussian integral on two tails. -/
@[expose] public noncomputable section
namespace Tangential
open Set Filter MeasureTheory Data
open scoped Topology
variable {D w u : Field} {c : Cells} {t : ℝ}

def Fades (w : Field) := ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ z, R ≤ z → ∀ s, |w (s,z)| ≤ ε

lemma Pulse.fades (h : Pulse c.upper w) (hc : c.Lines) : Fades (c.normalized w) := by
  intro ε hε
  have hp := hc.v₀_pos
  have hs := Real.sqrt_pos.mpr hp
  obtain ⟨R,hR⟩ := h.decays hc.isUpper (ε*c.v₀) (by positivity)
  refine ⟨R * Real.sqrt c.v₀, fun z hz s => ?_⟩
  rw [Cells.normalized,abs_div,abs_of_pos hp,div_le_iff₀ hp]
  apply (hR _ _).le
  exact ((le_div_iff₀ hs).mpr hz).trans ((le_abs_self _).trans (snd_le_mag (s / Real.sqrt c.v₀,z / Real.sqrt c.v₀)))

lemma Data.e_pos (x : ℝ) : 0 < eGauss x := by
  have := Rank.B_pos
  rw [eGauss,Rank.E_norm]
  exact div_pos (Rank.E_pos x) (by positivity)

lemma Data.RapidLine.dot_pos {f : Line} (h : RapidLine f) (hp : ∀ s, 0 < f s) :
    0 < dot f eGauss :=
  integral_pos_of_integrable_nonneg_ne_zero
    (h.cont.mul Rank.e_cont) (h.times e)
    (fun x => (mul_pos (hp x) (e_pos x)).le) (x := 0) (mul_pos (hp 0) (e_pos 0)).ne'

namespace Cells
lemma Lines.unscale_normalized (hc : c.Lines) (w : Field) : c.unscale (c.normalized w) = w := by
  ext x
  simp only [unscale,Cells.normalized,Pi.smul_apply,smul_eq_mul,dilate]
  have hp := hc.v₀_pos
  have hs := Real.sqrt_pos.mpr hp
  rw [mul_div_cancel_left₀ _ hs.ne',mul_div_cancel_left₀ _ hs.ne',mul_div_cancel₀ _ hp.ne']

lemma Lines.unscale_shift (hc : c.Lines) (w : Field) (t : ℝ) :
    c.unscale (shift w t) = shift (c.unscale w) (t / Real.sqrt c.v₀) := by
  have k := (Real.sqrt_pos.mpr hc.v₀_pos).ne'
  ext x
  simp only [unscale,shift,Pi.smul_apply,dilate,mul_add,mul_div_cancel₀ _ k]

namespace NormalizedDeficit
variable (hw : c.NormalizedDeficit w)
include hw

lemma shift (a : ℝ) : c.NormalizedDeficit (Tangential.shift w a) := by
  obtain ⟨C,hC⟩ := hw.1
  refine ⟨⟨C,fun x _ => hC (x.1,x.2+a) trivial⟩,smooth_shift hw.2.1 _,fun x => ?_⟩
  rw [lap_shift hw.2.1]
  exact hw.2.2 (x.1,x.2+a)

lemma pick (hc : c.Lines) (hp : ∀ x, 0 < w x) (hf : Fades w) :
    ∃ A : ℝ, 0 < A ∧ ∀ r ∈ Ioc 0 A, ∃ y, observe w y = r ∧
      ∀ t : ℝ, 0 ≤ t → ∀ s, w (s,t+y) ≤ 1/4 := by
  have hg := hw.reg hc (le_refl 0)
  have h0 : Control 0 w := Control.of_higher hg
  have h1 : Continuous (observe w) :=
    continuous_iff_continuousAt.mpr fun z => (observe_deriv hg z).continuousAt
  obtain ⟨R,hR⟩ := hf (1/4) (by norm_num)
  refine ⟨observe w R,(h0.slice R).dot_pos (fun x => hp _),fun r hr => ?_⟩
  let M := ∫ s, eGauss s
  have hm : 0 < M := integral_pos_of_integrable_nonneg_ne_zero Rank.e_cont RapidLine.e.int
    (fun s => (e_pos s).le) (x := 0) (e_pos 0).ne'
  obtain ⟨S,hS⟩ := hf (r/M) (div_pos hr.1 hm)
  let z := max R S
  have hb : observe w z ≤ r := by
    calc
      _ ≤ ∫ x, (r/M)*eGauss x :=
        integral_mono ((h0.slice z).times RapidLine.e) (RapidLine.e.int.const_mul _)
          (fun x => mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hS z (le_max_right ..) x))
            (e_pos x).le)
      _ = r := by rw [integral_const_mul]; exact div_mul_cancel₀ _ hm.ne'
  obtain ⟨y,hy,he⟩ := intermediate_value_Icc' (show R ≤ z from le_max_left ..)
    h1.continuousOn (show r ∈ Icc (observe w z) (observe w R) from ⟨hb,hr.2⟩)
  exact ⟨y,he,fun t ht s => (le_abs_self _).trans (hR _ (hy.1.trans (le_add_of_nonneg_left ht)) s)⟩

end NormalizedDeficit
end Cells
end Tangential

