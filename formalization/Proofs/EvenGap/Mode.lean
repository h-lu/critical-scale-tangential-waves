module
public import Proofs.Twist.Counts
public import Proofs.Ends.Green

/-! Real periodic eigenfields even in the tangential variable, normalized at their absolute maximum. -/
@[expose] public noncomputable section
namespace Tangential.EvenGap
open Set Filter MeasureTheory Real
open scoped ContDiff Topology


structure Mode (c : Cells) (W : Field) (T a : ℝ) (f : Field) : Prop where
  reg : ContDiff ℝ 2 f
  even : EvenZ f
  period : Period f T
  eq : ∀ x, lap f x = (2*c.U W x-a)*f x

structure Peak (c : Cells) (W : Field) (T a : ℝ) (f : Field) (p : Pt) : Prop
    extends Mode c W T a f where
  bound : Uniform univ f 1
  loc : p ∈ window T
  value : f p = 1
  potential : 2*c.U W p ≤ a

variable {c : Cells} {W f : Field} {T a : ℝ} {p : Pt}

lemma Mode.normalize (h : Mode c W T a f) (ht : 0 < T) (hd : NormalDecay f) (hn : f ≠ 0) :
    ∃ g p, Peak c W T a g p := by
  have h0 : ¬Uniform (window T) f 0 := by
    intro hh
    apply hn
    ext x
    obtain ⟨y,hy,e⟩ := h.period.on_window ht x
    exact e.trans (abs_nonpos_iff.mp (hh _ hy))
  obtain ⟨x,hx,hp,hm⟩ := hd.window_peak le_rfl h0
  let g := (f x)⁻¹ • f
  have hg : Mode c W T a g := by
    refine ⟨h.reg.const_smul (f x)⁻¹,fun s z => ?_,?_,fun y => ?_⟩
    · simp [g,h.even _ _]
    · change (f x)⁻¹ • shift f T = _
      rw [h.period]
    · simp only [g,lap_smul,Pi.smul_apply,smul_eq_mul,h.eq]
      ring
  have hv : g x = 1 := inv_mul_cancel₀ (abs_pos.mp hp)
  have hu : Uniform univ g 1 := by
    intro y _
    obtain ⟨q,hq,he⟩ := h.period.on_window ht y
    simp only [g,Pi.smul_apply,smul_eq_mul,abs_mul,abs_inv,he]
    exact (inv_mul_le_iff₀ hp).mpr (by rw [mul_one]; exact hm q hq)
  have hmax : IsLocalMax g x := Eventually.of_forall fun y =>
    ((le_abs_self _).trans (hu y (mem_univ _))).trans_eq hv.symm
  have hl := lap_nonpos hg.reg.continuous.continuousAt hmax
  rw [hg.eq,hv,mul_one] at hl
  exact ⟨g,x,hg,hu,hx,hv,sub_nonpos.mp hl⟩

lemma Peak.local_gradient (hc : c.Lines) (y : Pt) :
    ∃ A : ℝ, 0 < A ∧ ∀ {W T a f p}, PositiveCell c.upper W → |a| ≤ 1 →
      Peak c W T a f p → ∀ x ∈ square y 1, |dx f x| ≤ A ∧ |dy f x| ≤ A := by
  obtain ⟨B,hB,hb⟩ := hc.isUpper.amplitude_cap
  obtain ⟨C,hC⟩ := hc.1.2.2
  let K := 2*(|y.1|+2+|C|+B)+1
  have hk : 0 ≤ K := by unfold K; positivity
  refine ⟨2*1+K+1,by positivity,fun {W T a f p} hw ha h x hx => ?_⟩
  have hm : Uniform (square x 1) f 1 := fun q _ => h.bound q trivial
  have hl : Uniform (square x 1) (lap f) K := by
    intro q hq
    rw [h.eq,abs_mul]
    apply (mul_le_of_le_one_right (abs_nonneg _) (hm q hq)).trans
    apply (abs_sub ..).trans
    unfold K
    apply add_le_add _ ha
    rw [abs_mul,abs_of_pos zero_lt_two]
    apply mul_le_mul_of_nonneg_left _ zero_le_two
    apply (abs_sub ..).trans
    apply add_le_add _ ((hw.2.1.le_sup _).trans (hb _ hw))
    rw [liftLine,abs_of_pos (hc.isUpper.pos _)]
    linarith only [(abs_le.mp (hC q.1)).2,le_abs_self C,(square_abs hx).1,(square_abs hq).1]
  exact ⟨local_dx_bound h.reg zero_le_one hk hm hl,local_dy_bound h.reg zero_le_one hk hm hl⟩


lemma extract (hc : c.Lines) {W f : ℕ → Field} {T a : ℕ → ℝ} {p : ℕ → Pt}
    (hw : ∀ n, PositiveCell c.upper (W n)) (ha : ∀ n, |a n| ≤ 1)
    (h : ∀ n, Peak c (W n) (T n) (a n) (f n) (p n)) :
    ∃ (φ : ℕ → ℕ) (g : Field), StrictMono φ ∧ Continuous g ∧
      ∀ x, ∀ y : ℕ → Pt, Tendsto y atTop (𝓝 x) →
        Tendsto (fun n => f (φ n) (y n)) atTop (𝓝 (g x)) := by
  apply growing_extract (fun x => Eventually.of_forall fun n => (h n).bound x trivial)
  intro x
  obtain ⟨A,hA,b⟩ := Peak.local_gradient hc x
  refine ⟨A+A,by positivity,Eventually.of_forall fun n => ?_⟩
  exact fun _ => square_lip ((h n).reg.differentiable (by decide)) hA.le (b (hw n) (ha n) (h n))

end Tangential.EvenGap

