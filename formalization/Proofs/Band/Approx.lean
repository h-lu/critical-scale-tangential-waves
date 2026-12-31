module
public import Proofs.Band.Small

/-! Compactness of approximate Jacobi fields normalized on growing
windows. Pinning at (0,1) removes the translation of the limiting pulse. -/
@[expose] public noncomputable section
namespace Tangential.Band
open Set Filter MeasureTheory Floquet
open scoped Topology ContDiff
variable {c : Cells} {T ε : ℝ} {W f : Field}

def pin : Pt := (0,1)
def err (c : Cells) (W f : Field) := lap f - (2:ℝ) • (c.U W*f)

structure Approx (c : Cells) (T ε : ℝ) (W f : Field) : Prop where
  wave : Wave c.upper W T
  reg : ContDiff ℝ 2 f
  size : Uniform (window T) f 1
  value : f pin = 0
  residual : Uniform (window T) (err c W f) ε

namespace Approx

lemma gradient (hc : c.Lines) (p : Pt) :
    ∃ A : ℝ, 0 < A ∧ ∀ {T ε W f}, Approx c T ε W f → ε ≤ 1 → |p.2| + 2 ≤ T/2 →
      ∀ x ∈ square p 1, |dx f x| ≤ A ∧ |dy f x| ≤ A := by
  obtain ⟨B,hB,hb⟩ := hc.isUpper.amplitude_cap
  obtain ⟨C,hC⟩ := hc.1.2.2
  let K := 1+2*(|p.1|+2+|C|+B)
  have hk : 0 ≤ K := by unfold K; positivity
  refine ⟨2*1+K+1,by positivity,fun {T ε W f} h he ht x hx => ?_⟩
  have hm (y : Pt) (hy : y ∈ square x 1) : y ∈ window T := by
    change |y.2| ≤ T/2
    linarith only [ht,(square_abs hx).2,(square_abs hy).2]
  have hl : Uniform (square x 1) (lap f) K := by
    intro y hy
    have hy' := hm y hy
    have h1 := (h.wave.1.2.1.le_sup y).trans (hb W h.wave.1)
    have hh : lap f y = err c W f y + 2*c.U W y*f y := by
      simp only [err,Pi.sub_apply,Pi.smul_apply,Pi.mul_apply,smul_eq_mul]; ring
    rw [hh]
    apply (abs_add_le ..).trans
    apply add_le_add ((h.residual _ hy').trans he)
    rw [abs_mul]
    apply (mul_le_of_le_one_right (abs_nonneg _) (h.size _ hy')).trans
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply (abs_sub ..).trans
    rw [liftLine,abs_of_pos (hc.isUpper.pos _)]
    linarith only [(abs_le.mp (hC y.1)).2,le_abs_self C,(square_abs hx).1,(square_abs hy).1,h1]
  exact ⟨local_dx_bound h.reg zero_le_one hk (fun y hy => h.size y (hm y hy)) hl,
    local_dy_bound h.reg zero_le_one hk (fun y hy => h.size y (hm y hy)) hl⟩

section
variable {T ε : ℕ → ℝ} {D W : ℕ → Field}

lemma extract (hc : c.Lines) (ht : Tendsto T atTop atTop)
    (hd : ∀ n, Approx c (T n) (ε n) (W n) (D n)) (he : ∀ n, ε n ≤ 1) :
    ∃ (φ : ℕ → ℕ) (f : Field), StrictMono φ ∧ Continuous f ∧
      ∀ x, ∀ a : ℕ → Pt, Tendsto a atTop (𝓝 x) →
        Tendsto (fun n => D (φ n) (a n)) atTop (𝓝 (f x)) := by
  apply growing_extract
  · intro p
    filter_upwards [ht.eventually (eventually_ge_atTop (2*|p.2|))] with n hn
    exact (hd n).size _ (show |p.2| ≤ T n / 2 by linarith)
  intro p
  obtain ⟨B,hB,hb⟩ := gradient hc p
  refine ⟨B+B,by positivity,?_⟩
  filter_upwards [ht.eventually (eventually_ge_atTop (2*(|p.2|+2)))] with n hn
  exact fun _ => square_lip ((hd n).reg.differentiable (by decide)) hB.le
    (hb (hd n) (he n) (by linarith))

lemma local_limit (ht : Tendsto T atTop atTop) (hc : ∀ n, Continuous (D n))
    {B : ℝ} (hb : ∀ n, Uniform (window (T n)) (D n) B)
    (hf : Continuous f) (hl : ∀ p, Tendsto (fun n => D n p) atTop (𝓝 (f p))) :
    LocalLimit D f :=
  ⟨hf,hc,fun {_} => growing_test ht hc hb hl⟩

lemma limit (hc : c.Lines) (hq : c.PulseStatement) (ht : Tendsto T atTop atTop)
    (hd : ∀ n, Approx c (T n) (ε n) (W n) (D n)) (he : ∀ n, ε n ≤ 1)
    (hε : Tendsto ε atTop (𝓝 0)) (hf : Continuous f)
    (hl : ∀ p, Tendsto (fun n => D n p) atTop (𝓝 (f p))) :
    f pin = 0 ∧ BoundedField f ∧ SlowJacobi (c.U c.Q) f := by
  have hQ := ((hq.2.1 _).mpr rfl).1.1
  obtain ⟨B,_,hB⟩ := hc.isUpper.amplitude_cap
  have hwin (p : Pt) : ∀ᶠ n in atTop, p ∈ window (T n) := by
    filter_upwards [ht.eventually (eventually_ge_atTop (2*|p.2|))] with n hn
    exact show |p.2| ≤ T n / 2 by linarith
  have hb : BoundedField f :=
    ⟨1,fun p _ => le_of_tendsto (hl p).abs ((hwin p).mono fun n hn => (hd n).size p hn)⟩
  have hu := local_limit ht (fun n => (hd n).reg.continuous) (fun n => (hd n).size) hf hl
  have hw := tendsto_pi_nhds.mp (hc.long_wave hq (F:=W) (fun n => (hd n).wave) ht)
  let G : ℕ → Field := fun n => (2:ℝ) • (W n*D n) - err c (W n) (D n)
  have hg : LocalLimit G ((2:ℝ) • (c.Q*f)) := by
    apply local_limit ht (B:=2*B+1)
    · intro n
      have hc' := (hd n).wave.1.1.1.continuous
      have hd' := (hd n).reg.continuous
      exact (continuous_const.smul (hc'.mul hd')).sub ((cont_lap (hd n).reg).sub
        (continuous_const.smul (((hc.isUpper.continuous.comp continuous_fst).sub hc').mul hd')))
    · intro n p hp
      apply (abs_sub ..).trans
      apply add_le_add _ (((hd n).residual p hp).trans (he n))
      rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      rw [Pi.mul_apply,abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) ((hd n).size p hp)).trans
        (((hd n).wave.1.2.1.le_sup p).trans (hB _ (hd n).wave.1))
    · exact continuous_const.smul (hQ.1.1.continuous.mul hf)
    intro p
    have he' : Tendsto (fun n => err c (W n) (D n) p) atTop (𝓝 0) :=
      squeeze_zero_norm' ((hwin p).mono fun n hn => by
        rw [Real.norm_eq_abs]; exact (hd n).residual p hn) hε
    simpa only [sub_zero] using! (((hw p).mul (hl p)).const_mul 2).sub he'
  let V := (2:ℝ) • c.U c.Q
  have hv : ContDiff ℝ 1 V := (((contDiff_line hc.isUpper.smooth).of_le (show (1:ℕ∞ω) ≤ ∞ by simp)).sub
    (hQ.1.1.of_le (by decide))).const_smul (2:ℝ)
  have H := (hu.mul (V:=(2:ℝ) • liftLine c.upper)
    (continuous_const.smul (hc.isUpper.continuous.comp continuous_fst))).sub hg
  have h1 (n) : (2:ℝ) • liftLine c.upper * D n - G n = lap (D n) := by
    ext p
    simp only [G,err,Cells.U,Pi.sub_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have h2 : (2:ℝ) • liftLine c.upper * f - (2:ℝ) • (c.Q*f) = V*f := by
    ext p
    simp only [V,Cells.U,Pi.sub_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul]
    ring
  simp_rw [h1,h2] at H
  obtain ⟨hr,hk⟩ := hu.poisson hv (fun n => (hd n).reg) H
  refine ⟨tendsto_nhds_unique (hl pin) (tendsto_const_nhds.congr fun n => (hd n).value.symm),
    hb,hr,fun p => ?_,hb.subexp⟩
  rw [hk]
  exact neg_add_cancel _
end
end Approx
end Tangential.Band
