module
public import Proofs.Orbits.Exclude

/-! Every translated limit of an aperiodic end is zero. The normal
maximum then gives uniform decay on that end. -/
public noncomputable section
namespace Tangential
open Filter Set Data
open scoped Topology
variable {c : Cells} {W : Field} {m : ℝ}

lemma Cells.Lines.signal_constant (hc : c.Lines) (hw : PositiveCell c.upper W)
    (hs : ∀ z, c.signal W z = m) : W = liftLine c.w₀ := by
  have hz : c.signal W = fun _ => m := funext hs
  have hp (a : ℝ) : shift W a = W := by
    rw [← hc.signal_contact hw hw (a:=0) (b:=a) ((hs 0).trans (hs a).symm)
      (by rw [hz,deriv_const,deriv_const]),shift_zero]
  let f := fun s => W (s,0)
  have he : W = liftLine f := by
    ext x
    simpa only [shift,zero_add,liftLine,f] using (congrFun (hp x.2) (x.1,0))
  rw [he] at hw ⊢
  rw [(hc.deficit.positive_lift_iff hc.isUpper _).mp hw]

lemma Aperiodic.translated_limit (h : Aperiodic W) (hc : c.Lines) (hw : PositiveCell c.upper W)
    {z : ℕ → ℝ} (hz : Tendsto z atTop atTop)
    {f : Field} (hf : Continuous f)
    (hl : ∀ x, Tendsto (fun n => shift W (z n) x) atTop (𝓝 (f x))) : f = 0 := by
  by_contra hn
  obtain ⟨m,hm,hne⟩ := h.signal_limit hc hw
  have hp := hc.isUpper.limit (F:=fun n => shift W (z n)) (fun n => hw.shift _) hf hl hn
  obtain ⟨B,hB⟩ := hw.2.1
  have hs (a : ℝ) : c.signal f a = m := by
    have ht := hc.signal_limit (F:=fun n => shift W (z n))
      (fun n => (hw.shift _).1.1.continuous) (B:=B) (fun n x => hB _ trivial) hl a
    simp_rw [hc.signal_shift] at ht
    exact tendsto_nhds_unique ht (hm.comp (tendsto_atTop_add_const_left atTop a hz))
  apply hne
  rw [← hs 0,hc.signal_constant hp hs,c.signal_line]

theorem Aperiodic.fades (h : Aperiodic W) (hc : c.Lines) (hw : PositiveCell c.upper W) :
    Fades W := by
  intro ε hε
  by_contra! hn
  choose z hz s hs using fun n : ℕ => hn n
  have ht : Tendsto z atTop atTop := tendsto_atTop_mono hz tendsto_natCast_atTop_atTop
  obtain ⟨φ,f,hφ,hf,hl⟩ := hc.isUpper.extract (F:=fun n => shift W (z n)) (fun n => hw.shift _)
  have he := h.translated_limit hc hw (ht.comp hφ.tendsto_atTop) hf hl
  have hh : ε ≤ f (0,0) := by
    apply ge_of_tendsto' (hl (0,0))
    intro n
    have hx := hs (φ n)
    rw [abs_of_pos (hw.2.2 _)] at hx
    simpa only [shift,zero_add] using hx.le.trans (hw.max_normal hc.isUpper _ _)
  exact hε.not_ge (by simpa only [he,Pi.zero_apply] using hh)

lemma NormalDecay.small_normal (h : NormalDecay W) {ε : ℝ} (hε : 0 < ε) :
    ∃ R, ∀ x : Pt, R ≤ |x.1| → |W x| < ε := by
  obtain ⟨C,_,hh⟩ := h.2 1 one_pos
  have ht : Tendsto (fun t : ℝ => C * Real.exp (-t)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,mul_zero] using
      (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul C
  obtain ⟨R,hR⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds hε))
  refine ⟨R,fun x hx => ?_⟩
  exact (hh () x).trans_lt (by simpa only [neg_one_mul] using hR _ hx)

theorem Aperiodic.decays (h : Aperiodic W) (hc : c.Lines) (hw : PositiveCell c.upper W) :
    Decays W := by
  intro ε hε
  obtain ⟨A,hA⟩ := h.fades hc hw (ε/2) (half_pos hε)
  obtain ⟨B,hB⟩ := h.reverse.fades hc hw.reverse (ε/2) (half_pos hε)
  obtain ⟨C,hC⟩ := (hw.normal_decay hc.isUpper).small_normal hε
  refine ⟨2*max C (max A B),fun x hx => ?_⟩
  have hh := hx.trans (mag_le_norm x)
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs] at hh
  rcases le_total |x.2| |x.1| with h1|h1
  · rw [max_eq_left h1] at hh
    exact hC x (by linarith only [hh,le_max_left C (max A B)])
  rw [max_eq_right h1] at hh
  rcases le_total 0 x.2 with ht|ht
  · rw [abs_of_nonneg ht] at hh
    exact (hA x.2 (by linarith only [hh,le_max_right C (max A B),le_max_left A B]) x.1).trans_lt
      (half_lt_self hε)
  rw [abs_of_nonpos ht] at hh
  have he := hB (-x.2) (by linarith only [hh,le_max_right C (max A B),le_max_right A B]) x.1
  simpa only [rev,neg_neg] using he.trans_lt (half_lt_self hε)

theorem Aperiodic.pulse (h : Aperiodic W) (hc : c.Lines) (hw : PositiveCell c.upper W) :
    Pulse c.upper W := (hc.isUpper.pulse_iff _).mpr ⟨hw,h.decays hc hw⟩

end Tangential
